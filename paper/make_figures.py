#!/usr/bin/env python3
"""Generate Figures 1 and 2 of paper/c1_addendum.tex as vector PDFs.

Run from the repository root:

    python3 paper/make_figures.py          # writes paper/figures/*.pdf
    python3 paper/make_figures.py --png    # also writes 300-DPI PNG previews

Every plotted value is read from c1_audit/ or lean/. Before drawing, the script rebuilds both
archived B5 formulas from the definition in lean/PackingC1Certs/Direct.lean and compares them with
the archived files byte for byte. It then compares the audit reports and the Lean axiom audit with
the numbers printed in the paper, and stops the run on any disagreement. It runs no solver and no
proof checker. Figures are drawn at their placed width (6.50 in), so font sizes print at true size.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
from collections import Counter
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib import font_manager  # noqa: E402
from matplotlib.patches import Patch, Rectangle  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
PROOFS = ROOT / "c1_audit" / "proofs"
REPORTS = ROOT / "c1_audit" / "reports"
LEAN = ROOT / "lean"

WIDTH = 6.50  # inches: US Letter with 1 in side margins

BLACK = "#000000"
GRID = "#5a6772"
# Okabe-Ito colors
BLUE = "#0072B2"
SKY = "#56B4E9"
ORANGE = "#E69F00"
VERMILLION = "#D55E00"

# Numbers printed in paper/c1_addendum.tex
PAPER_SHA = {
    "C1_B5_k9_pure_direct.cnf": "a803771ad4c5d6304b261549645f2e93d2bd2171742196ee107336e6b47a0ab9",
    "C1_B5_k9_pure_cover.cnf": "09d99b45fbcca39fad887c5025eb9ce48f0661ad2e74613be11d9de8af280080",
    "C1_B5_k9_pure_cover.blrat": "34d58012d3fe7619c6e50c306fedf99f77c9426d9014ce8548e46287aa8d2b48",
}
PAPER_CONFLICTS_B5 = {1: 240, 2: 240, 3: 657, 4: 1191, 5: 1785, 6: 2385, 7: 2940, 8: 3408, 9: 3762}
# (radius, colors) -> (vertices, variables, clauses) of the direct formula
PAPER_DIRECT = {(5, 9): (91, 819, 16_699), (6, 10): (127, 1_270, 33_577), (7, 11): (169, 1_859, 61_624)}
PAPER_CNC = {
    "B5_k9_symmetry_free_cnc": {
        "vertices": 91, "vars": 819, "clauses": 16_699, "total_leaves": 72, "leaves_verified": 72,
        "leaves_sat": 0, "leaves_timeout_or_skipped": 0, "cover_cake_lpr_verified": True,
        "cover_blrat_bytes": 13_426, "cover_blrat_sha256": PAPER_SHA["C1_B5_k9_pure_cover.blrat"],
        "base_cnf_sha256": PAPER_SHA["C1_B5_k9_pure_direct.cnf"], "fully_proven_symmetry_free": True,
        "wall_s": 42.451, "sum_solve_s": 230.435, "sum_check_s": 92.75, "max_leaf_solve_s": 30.877,
        "total_blrat_bytes": 1_669_098_520,
    },
    "B6_k10_symmetry_free_cnc": {
        "vertices": 127, "vars": 1_270, "clauses": 33_577, "total_leaves": 90, "leaves_verified": 1,
        "leaves_sat": 0, "leaves_timeout_or_skipped": 71, "cover_cake_lpr_verified": True,
        "cover_blrat_bytes": 19_419, "fully_proven_symmetry_free": False,
        "cover_blrat_sha256": "95109a35d28abcdd8b636de86420444961d26ae9f4c1d65fc3c75974ded4f83a",
        "base_cnf_sha256": "fb18d5a163c12e3b39dbb0e1b96fea253d37b77c8ff96fbdfaffd866c9418298",
        "wall_s": 185.002, "sum_solve_s": 1433.954, "sum_check_s": 33.246, "max_leaf_solve_s": 45.029,
        "total_blrat_bytes": 1_334_709_603,
    },
}
# radius -> (colors, vertices, origin pins that make the formula unsatisfiable)
PAPER_PINS = {2: (6, 19, [3, 4, 5, 6]), 3: (8, 37, [4]), 4: (9, 61, [5, 6])}
PAPER_B7 = {
    "total_vars": 6_375, "total_clauses": 32_190, "domains_and_triangles_equisat": 6_378,
    "direct_binary_conflicts_colors_1_to_5": 8_415, "spatial_tree_conflicts_colors_6_to_11_equisat": 9_725,
    "phi_minimizing_dominance_clauses": 507, "d6_z2_symmetry_breaking_clauses": 7_165,
    "d6_central_color11_unit_clauses": 79,
}
PAPER_B7_SHA = "7d82c6e641f80debac2911dfbcd5457bc07c13dec0cd7b979776f07c7313ea3c"
# radius -> (colors, variables of the optimized formula)
PAPER_POSITIVE = {1: (3, 155), 2: (6, 824), 3: (8, 1_789), 4: (9, 2_652), 5: (10, 3_587), 6: (11, 5_338)}
PAPER_WITNESS = {
    "cnf_vars": 3_587, "default_lits_printed": 2_509, "modelalllits_true_lits_printed": 3_587,
    "omitted_count": 1_078, "default_unsat_if_missing_false": 67, "default_unsat_if_missing_true": 1_522,
}
# (theorem, file, line, uses Classical.choice), in the order of lean/AXIOM_AUDIT.txt
PAPER_LEAN = [
    ("mem_intRange", "Direct.lean", 23, False),
    ("mem_triBall", "Direct.lean", 36, False),
    ("validBallColoring_satisfies_cnf", "Direct.lean", 64, False),
    ("directCNF_colorClause", "Direct.lean", 112, False),
    ("directCNF_distanceClause", "Direct.lean", 118, False),
    ("cover_split_unsat_sound", "Cover.lean", 14, True),
    ("b5_k9_direct_sound", "Cover.lean", 59, False),
    ("b5_k9_cover_tautology_unsat", "Cover.lean", 64, False),
    ("b5_k9_direct_unsat_of_leaves", "Cover.lean", 98, True),
    ("b5_k9_no_coloring_of_leaves", "Cover.lean", 102, True),
]

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.cal": "Liberation Sans",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "DejaVu Sans",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 5,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

Vertex = tuple[int, int]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"Receipt check failed: {message}")


def require_fields(actual: dict, expected: dict, name: str) -> None:
    for key, value in expected.items():
        require(actual[key] == value, f"{name}: {key} is {actual[key]!r}, the paper prints {value!r}")


def load_report(name: str) -> dict:
    return json.loads((REPORTS / name).read_text(encoding="utf-8"))


# Definitions of lean/PackingC1Certs/Direct.lean: triDist, distS2, triBall and directCNF.
def distance(p: Vertex, q: Vertex) -> int:
    dx, dy = p[0] - q[0], p[1] - q[1]
    return max(abs(dx), abs(dy), abs(dx + dy))


def threshold(color: int) -> int:
    return max(1, color - 1)


def ball(radius: int) -> list[Vertex]:
    side = range(-radius, radius + 1)
    return [(x, y) for x in side for y in side if distance((0, 0), (x, y)) <= radius]


def direct_clauses(vertices: list[Vertex], k: int) -> list[str]:
    """Clause lines in the order of directCNF, with DIMACS variables k*i + c for c = 1..k."""
    lines = [" ".join(str(k * i + c) for c in range(1, k + 1)) + " 0" for i in range(len(vertices))]
    for i, u in enumerate(vertices):
        for j in range(i + 1, len(vertices)):
            d = distance(u, vertices[j])
            lines += [f"-{k * i + c} -{k * j + c} 0" for c in range(1, k + 1) if d <= threshold(c)]
    return lines


def dimacs(variables: int, lines: list[str]) -> bytes:
    return (f"p cnf {variables} {len(lines)}\n" + "\n".join(lines) + "\n").encode("ascii")


def conflict_counts(radius: int, k: int) -> dict[int, int]:
    """Number of vertex pairs at distance at most threshold(c), for each color c."""
    vertices = ball(radius)
    pairs = Counter(distance(u, v) for i, u in enumerate(vertices) for v in vertices[i + 1:])
    return {c: sum(n for d, n in pairs.items() if d <= threshold(c)) for c in range(1, k + 1)}


def check_formulas() -> tuple[list[Vertex], dict[int, int]]:
    """Rebuild both archived B5 formulas and return the vertices and the conflict count per color."""
    for name, digest in PAPER_SHA.items():
        require(hashlib.sha256((PROOFS / name).read_bytes()).hexdigest() == digest, f"SHA-256 of {name}")
    require((PROOFS / "C1_B5_k9_pure_cover.blrat").stat().st_size == 13_426, "cover proof size")

    for (radius, k), (n, variables, clauses) in PAPER_DIRECT.items():
        require(len(ball(radius)) == n == 3 * radius * radius + 3 * radius + 1, f"B{radius}: vertex count")
        require(n * k == variables, f"B{radius}: variable count")
        require(n + sum(conflict_counts(radius, k).values()) == clauses, f"B{radius}: clause count")

    vertices, k = ball(5), 9
    origin, neighbor = vertices.index((0, 0)), vertices.index((1, 0))
    require((origin, neighbor) == (45, 56), "indices of the two center vertices")
    direct = direct_clauses(vertices, k)
    cubes = [(k * origin + a, k * neighbor + b) for a in range(1, 10) for b in range(1, 10) if a != b]
    require(len(cubes) == 72 and cubes[0] == (406, 506) and cubes[-1] == (414, 512), "72 cubes")
    cover = direct + [f"-{a} -{b} 0" for a, b in cubes]
    archived = (PROOFS / "C1_B5_k9_pure_direct.cnf").read_bytes()
    require(archived == dimacs(819, direct), "direct formula equals the Lean definition byte for byte")
    require((PROOFS / "C1_B5_k9_pure_cover.cnf").read_bytes() == dimacs(819, cover),
            "cover formula equals the Lean definition byte for byte")

    counts: Counter[int] = Counter()
    for line in archived.decode("ascii").splitlines()[1:]:
        if line.startswith("-"):
            counts[(-int(line.split()[0]) - 1) % k + 1] += 1
    require(dict(counts) == PAPER_CONFLICTS_B5 == conflict_counts(5, 9), "conflict clauses per color")
    require(sum(counts.values()) == 16_608, "total conflict clauses")
    return vertices, dict(sorted(counts.items()))


def check_b7_counts() -> None:
    """Recompute the B7 family sizes that have a closed description."""
    vertices = ball(7)
    inside = set(vertices)
    triangles = sum(
        (x + 1, y) in inside and third in inside for x, y in vertices for third in ((x, y + 1), (x + 1, y - 1))
    )
    require(triangles == 294, "unit triangles of B7")
    require(36 * len(vertices) + triangles == PAPER_B7["domains_and_triangles_equisat"], "domain clauses")
    require(3 * len(vertices) == PAPER_B7["phi_minimizing_dominance_clauses"], "dominance clauses")
    conflicts = conflict_counts(7, 11)
    require(sum(conflicts[c] for c in range(1, 6)) == PAPER_B7["direct_binary_conflicts_colors_1_to_5"],
            "direct conflicts, colors 1 to 5")
    require(sum(conflicts[c] for c in range(6, 12)) == 53_040, "direct conflicts, colors 6 to 11")

    def orbit_representative(x: int, y: int) -> Vertex:
        images = []
        for _ in range(6):
            images += [(x, y), (y, x)]
            x, y = x + y, -x
        return min(images)

    central = ball(5)
    orbits = {orbit_representative(x, y) for x, y in central}
    require(len(orbits) == 12, "dihedral orbits of B5")
    require(len(central) - len(orbits) == PAPER_B7["d6_central_color11_unit_clauses"], "central unit clauses")


def check_reports() -> tuple[dict[int, dict[int, bool]], dict[str, int]]:
    """Compare the three JSON reports with the paper; return pin outcomes and B7 family sizes."""
    report = load_report("c1_sym_audit_v2_report.json")
    for name, expected in PAPER_CNC.items():
        require_fields(report[name], expected, name)

    pins: dict[int, dict[int, bool]] = {}
    for control in report["wrong_origin_pin_negative_control"]["controls"]:
        radius = control["radius"]
        k, n, unsat = PAPER_PINS[radius]
        require(control["k"] == k and len(ball(radius)) == n, f"B{radius}: control size")
        require(control["unpinned_sat_independently_verified"] is True, f"B{radius}: unpinned coloring")
        require(control["false_unsat_cake_verified_pins"] == unsat, f"B{radius}: unsatisfiable pins")
        outcomes = control["pin_outcomes"]
        require(sorted(map(int, outcomes)) == list(range(1, k + 1)), f"B{radius}: one outcome per color")
        for color, outcome in outcomes.items():
            expected = "FALSE_UNSAT_CAKE_VERIFIED" if int(color) in unsat else "SAT"
            require(outcome == expected, f"B{radius}: pin {color}")
        pins[radius] = {int(color): outcome == "SAT" for color, outcome in outcomes.items()}
    require(set(pins) == set(PAPER_PINS), "three control balls")

    b7 = report["B7_k11_and_triharness_audit"]
    require(b7["base_cnf_sha256"] == PAPER_B7_SHA, "B7 formula digest")
    require(b7["cover_tautology_cake_lpr_verified"] is True and b7["cover_check_s"] == 0.023, "B7 cover")
    require(b7["veripb_cakepb_installed_in_guest"] is False, "no pseudo-Boolean checker in the audit")
    families = b7["clause_decomposition_B7_k11"]
    require_fields(families, PAPER_B7, "B7 clause families")
    sizes = {key: families[key] for key in (
        "domains_and_triangles_equisat", "direct_binary_conflicts_colors_1_to_5",
        "spatial_tree_conflicts_colors_6_to_11_equisat", "phi_minimizing_dominance_clauses",
        "d6_z2_symmetry_breaking_clauses")}
    require(sum(sizes.values()) == families["total_clauses"], "five families add up to 32,190")
    extracted = {row["radius"]: row["extracted_coloring_independently_verified"]
                 for row in b7["triharness_positive_equisat_B1_to_B6"]}
    require(extracted == {1: True, 2: True, 3: True, 4: True, 5: False, 6: False},
            "first pass over the positive controls")

    second = load_report("equisat_verify.json")
    for row in second["b1_to_b6_modelalllits_true"]:
        require((row["exact_chi_s2"], row["nv"]) == PAPER_POSITIVE[row["radius"]], "positive control size")
        require(row["verified"] is True and row["unsat_cls"] == 0, "positive control coloring")
    require(len(second["b1_to_b6_modelalllits_true"]) == 6, "six positive controls")
    require_fields(second["cadical_310_omitted_bve_check"], PAPER_WITNESS, "witness output")

    first = load_report("c1_sym_audit_report.json")
    require(first["B5_k9_symmetry_free"]["solve_s"] == 120.003, "single B5 run")
    require(first["B6_k10_symmetry_free"]["solve_s"] == 240.004, "single B6 run")
    b7_first = first["B7_k11_structural_audit"]
    require(b7_first["cover_tautology_cake_lpr_verified"] is False and b7_first["cover_check_s"] == 0.068,
            "B7 cover in the first report")
    require((b7_first["pure_direct_clauses_missing_from_base"],
             b7_first["extra_clauses_in_base_vs_pure_direct"]) == (57_281, 27_842), "raw B7 comparison")
    for control in first["wrong_origin_pin_negative_control"]["controls"]:
        require(control["false_unsat_origin_pins"] == PAPER_PINS[control["radius"]][2], "pins in the first report")
    return pins, sizes


def check_lean() -> None:
    """Check theorem names, line numbers, axioms and forbidden tokens."""
    sources = {name: (LEAN / "PackingC1Certs" / name).read_text(encoding="utf-8")
               for name in ("Direct.lean", "Cover.lean")}
    found = [(match.group(1), name, text.count("\n", 0, match.start()) + 1)
             for name, text in sources.items() for match in re.finditer(r"^theorem (\w+)", text, re.MULTILINE)]
    require(sorted(found) == sorted(entry[:3] for entry in PAPER_LEAN), "Lean theorem names and lines")
    for name, text in sources.items():
        require(not re.search(r"\b(sorry|admit|native_decide|axiom)\b", text), f"forbidden token in {name}")
    audit = re.findall(r"^'PackingC1Certs\.(\w+)' depends on axioms: \[(.*)\]$",
                       (LEAN / "AXIOM_AUDIT.txt").read_text(encoding="utf-8"), re.MULTILINE)
    expected = [(name, "propext, Classical.choice, Quot.sound" if choice else "propext, Quot.sound")
                for name, _, _, choice in PAPER_LEAN]
    require(audit == expected, "Lean axiom audit")


def add_axes_inches(fig, left: float, bottom: float, width: float, height: float):
    """Add axes at a position given in inches."""
    fig_w, fig_h = fig.get_size_inches()
    return fig.add_axes([left / fig_w, bottom / fig_h, width / fig_w, height / fig_h])


def add_grid(ax, axis: str = "y") -> None:
    ax.grid(axis=axis, linestyle="--", linewidth=0.5, color=GRID, alpha=0.35)


def save(fig, name: str, png: bool) -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT / f"{name}.pdf"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    print(f"Generated {pdf_path.relative_to(ROOT)}")
    if png:
        png_path = OUT / f"{name}.png"
        fig.savefig(png_path, dpi=300)
        print(f"Generated {png_path.relative_to(ROOT)}")
    plt.close(fig)


def fig1_direct_formula(vertices: list[Vertex], counts: dict[int, int], png: bool) -> None:
    fig = plt.figure(figsize=(WIDTH, 3.30))

    # (a) The ball B5 with the vertex index used in the formula.
    ax = add_axes_inches(fig, 0.05, 0.38, 2.97, 2.62)
    position = {(x, y): (x + y / 2, y * math.sqrt(3) / 2) for x, y in vertices}
    for (x, y), (px, py) in position.items():
        for other in ((x + 1, y), (x, y + 1), (x + 1, y - 1)):
            if other in position:
                qx, qy = position[other]
                ax.plot([px, qx], [py, qy], color=GRID, linewidth=0.5, zorder=1)
    fills = {(0, 0): ORANGE, (1, 0): SKY}
    for index, vertex in enumerate(vertices):
        px, py = position[vertex]
        ax.plot([px], [py], linestyle="none", marker="o", markersize=13.5, zorder=2, markeredgecolor=BLACK,
                markeredgewidth=0.5, markerfacecolor=fills.get(vertex, "#FFFFFF"))
        ax.text(px, py, str(index), ha="center", va="center_baseline", zorder=3)
    ax.set_aspect("equal")
    ax.set_xlim(-5.4, 5.4)
    ax.set_ylim(-4.76, 4.76)
    ax.axis("off")
    ax.set_title(f"(a) Vertex order of $B_5$, {len(vertices)} vertices")
    handles = [
        plt.Line2D([], [], linestyle="none", marker="o", markersize=8, markerfacecolor=color,
                   markeredgecolor=BLACK, markeredgewidth=0.5, label=f"{vertices.index(v)}: ({v[0]}, {v[1]})")
        for v, color in fills.items()
    ]
    fig.legend(handles=handles, loc="center", bbox_to_anchor=(1.535 / WIDTH, 0.20 / 3.30), ncol=2, frameon=False,
               handletextpad=0.2, columnspacing=1.6, borderpad=0)

    # (b) Conflict clauses for each color, counted in the archived formula.
    ax = add_axes_inches(fig, 3.85, 0.48, 2.50, 2.52)
    colors = sorted(counts)
    ax.barh(colors, [counts[c] for c in colors], height=0.66, color=BLUE, edgecolor=BLACK, linewidth=0.6, zorder=2)
    for c in colors:
        ax.text(counts[c] + 60, c, f"{counts[c]:,}", ha="left", va="center")
    ax.set_yticks(colors)
    ax.set_yticklabels([f"{c} ({threshold(c)})" for c in colors])
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(max(colors) + 0.6, min(colors) - 0.6)
    ax.set_xlim(0, 4600)
    ax.set_xticks(range(0, 4001, 1000))
    ax.set_xticklabels([f"{tick:,}" for tick in range(0, 4001, 1000)])
    ax.set_xlabel("Conflict clauses")
    ax.set_ylabel("Color (distance threshold)")
    ax.set_title(f"(b) Conflict clauses, {sum(counts.values()):,} in total")
    add_grid(ax, "x")
    save(fig, "fig1_direct_formula", png)


def fig2_controls_and_provenance(pins: dict[int, dict[int, bool]], sizes: dict[str, int], png: bool) -> None:
    height = 2.70
    fig = plt.figure(figsize=(WIDTH, height))

    # (a) Outcome of fixing each color at the origin.
    ax = add_axes_inches(fig, 0.82, 0.82, 2.36, 1.56)
    radii = sorted(pins)
    for row, radius in enumerate(radii):
        for color, satisfiable in pins[radius].items():
            ax.add_patch(Rectangle((color - 0.46, row - 0.40), 0.92, 0.80, facecolor=SKY if satisfiable else ORANGE,
                                   edgecolor=BLACK, linewidth=0.6))
            ax.text(color, row, "S" if satisfiable else "U", ha="center", va="center_baseline")
    ax.set_xlim(0.4, 9.6)
    ax.set_ylim(len(radii) - 0.5, -0.5)
    ax.set_xticks(range(1, 10))
    ax.set_yticks(range(len(radii)))
    ax.set_yticklabels([f"$B_{radius}$, $k$ = {len(pins[radius])}" for radius in radii])
    ax.tick_params(axis="both", length=0)
    for side in ("left", "bottom"):
        ax.spines[side].set_visible(False)
    ax.set_xlabel("Color fixed at the origin")
    ax.set_title("(a) Origin pin outcomes")
    fig.legend(
        handles=[Patch(facecolor=SKY, edgecolor=BLACK, linewidth=0.6, label="S: satisfiable"),
                 Patch(facecolor=ORANGE, edgecolor=BLACK, linewidth=0.6, label="U: unsatisfiable")],
        loc="center", bbox_to_anchor=(2.00 / WIDTH, 0.18 / height), ncol=2, frameon=False,
        handlelength=1.0, handletextpad=0.4, columnspacing=1.2, borderpad=0,
    )

    # (b) Clause families of the optimized B7 formula.
    rows = [
        ("Domain, triangle", "domains_and_triangles_equisat", BLUE),
        ("Direct, colors 1 to 5", "direct_binary_conflicts_colors_1_to_5", BLUE),
        ("Tree, colors 6 to 11", "spatial_tree_conflicts_colors_6_to_11_equisat", BLUE),
        ("Dominance", "phi_minimizing_dominance_clauses", VERMILLION),
        ("Symmetry breaking", "d6_z2_symmetry_breaking_clauses", VERMILLION),
    ]
    ax = add_axes_inches(fig, 4.66, 0.82, 1.72, 1.56)
    for row, (_, key, color) in enumerate(rows):
        ax.barh(row, sizes[key], height=0.62, color=color, edgecolor=BLACK, linewidth=0.6, zorder=2)
        ax.text(sizes[key] + 180, row, f"{sizes[key]:,}", ha="left", va="center")
    ax.set_yticks(range(len(rows)))
    ax.set_yticklabels([label for label, _, _ in rows])
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(len(rows) - 0.5, -0.5)
    ax.set_xlim(0, 12_800)
    ax.set_xticks([0, 5_000, 10_000])
    ax.set_xticklabels(["0", "5,000", "10,000"])
    ax.set_xlabel("Clauses")
    ax.set_title(f"(b) $B_7$ formula, {sum(sizes.values()):,} clauses")
    add_grid(ax, "x")
    fig.legend(
        handles=[Patch(facecolor=BLUE, edgecolor=BLACK, linewidth=0.6, label="Coloring constraint"),
                 Patch(facecolor=VERMILLION, edgecolor=BLACK, linewidth=0.6, label="Needs the lemma")],
        loc="center", bbox_to_anchor=(5.02 / WIDTH, 0.18 / height), ncol=2, frameon=False,
        handlelength=1.0, handletextpad=0.4, columnspacing=1.2, borderpad=0,
    )
    save(fig, "fig2_controls_and_provenance", png)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate the vector figures of paper/c1_addendum.tex")
    parser.add_argument("--png", action="store_true", help="also write 300-DPI PNG previews")
    args = parser.parse_args()

    for family in ("Liberation Sans", "DejaVu Sans"):
        font_manager.findfont(family, fallback_to_default=False)  # raises ValueError if absent

    vertices, counts = check_formulas()
    check_b7_counts()
    pins, sizes = check_reports()
    check_lean()
    print("Receipt checks passed: both B5 formulas rebuilt byte for byte; 3 reports; 10 Lean theorems")
    fig1_direct_formula(vertices, counts, args.png)
    fig2_controls_and_provenance(pins, sizes, args.png)


if __name__ == "__main__":
    main()
