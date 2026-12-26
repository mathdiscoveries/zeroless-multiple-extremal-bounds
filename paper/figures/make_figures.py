"""Generate all three distinct 300-DPI figures for zeroless-multiple-extremal-bounds."""

import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np


OUT_DIR = Path(__file__).resolve().parent
NUMBERS_PATH = OUT_DIR.parent / "numbers.json"


def load_numbers() -> dict:
    """Load shared horizons and verified values emitted by compute.py."""
    data = json.loads(NUMBERS_PATH.read_text(encoding="utf-8"))
    return {k: v["raw"] for k, v in data["values"].items()}


VALS = load_numbers()

NAVY = "#1B365D"
TEAL = "#2A8C82"
CRIMSON = "#B83A2D"
GOLD = "#C88A1E"
SLATE = "#5B6770"
PALE_BLUE = "#DCE6F2"

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    "font.size": 8.5,
    "axes.titlesize": 9.2,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.3,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 7.6,
    "axes.edgecolor": "#444444",
    "axes.linewidth": 0.7,
    "grid.color": "#D9DFE6",
    "grid.linewidth": 0.5,
    "legend.fontsize": 7.2,
})


def is_zeroless(m: int, b: int) -> bool:
    if m <= 0:
        return False
    while m > 0:
        if m % b == 0:
            return False
        m //= b
    return True


def min_z(n: int, b: int) -> int:
    k = 1
    while not is_zeroless(k * n, b):
        k += 1
    return k


def is_power_plus_one(n: int, b: int) -> bool:
    if n <= b:
        return False
    x = n - 1
    while x > 1 and x % b == 0:
        x //= b
    return x == 1


def is_window_admissible(b: int, n: int) -> bool:
    ds = []
    x = n
    while x > 0:
        ds.append(x % b)
        x //= b
    L = len(ds)
    for g in range(1, L):
        if all(1 <= sum(ds[i : i + g]) <= b - 1 for i in range(L - g + 1)):
            return True
    return False


def cantor_intervals(b: int, depth: int) -> list[tuple[float, float]]:
    """Return cylinder intervals [lo, hi] of K_b at given digit depth."""
    prefixes = [0]
    for _ in range(depth):
        nxt = []
        for p in prefixes:
            for d in range(1, b):
                nxt.append(p * b + d)
        prefixes = nxt
    scale = b**depth
    lo_off = 1.0 / ((b - 1) * scale)
    hi_off = 1.0 / scale
    return [(p / scale + lo_off, p / scale + hi_off) for p in prefixes]


def make_hero() -> None:
    fig, axes = plt.subplots(1, 3, figsize=(11.2, 2.95), dpi=300)
    fig.patch.set_facecolor("white")

    # Panel (a): Peak normalized ratio across bases b = 2, 3, 4, 5, 6, 8, 10
    ax = axes[0]
    bases = [2, 3, 4, 5, 6, 8, 10]
    b2_n = int(VALS["b2_first_fail"])
    b2_z = int(VALS["b2_z_11"])
    b3_peak_n = int(VALS["b3_second_fail"])
    b3_peak_z = int(VALS["b3_z_2644"])
    peaks_raw = [b2_z / (b2_n - 2), (2 * b3_peak_z) / (b3_peak_n - 2), 1.0, 1.0, 1.0, 1.0, 1.0]
    peaks_plot = [min(v, 2.25) for v in peaks_raw]
    non_eq_max = [
        None,
        None,
        int(VALS["b4_runner_num"]) / int(VALS["b4_runner_den"]),
        int(VALS["b5_runner_num"]) / int(VALS["b5_runner_den"]),
        int(VALS["b6_runner_num"]) / int(VALS["b6_runner_den"]),
        int(VALS["b8_runner_num"]) / int(VALS["b8_runner_den"]),
        int(VALS["b10_runner_num"]) / int(VALS["b10_runner_den"]),
    ]

    xs = np.arange(len(bases))
    colors = [CRIMSON, CRIMSON, NAVY, NAVY, NAVY, NAVY, NAVY]
    ax.bar(xs, peaks_plot, width=0.58, color=colors, alpha=0.88, zorder=3)
    for i in range(2, len(bases)):
        ax.bar(xs[i], non_eq_max[i], width=0.34, color=TEAL, alpha=0.95, zorder=4)
    ax.axhline(1.0, color=GOLD, linestyle="--", linewidth=1.1, zorder=5)
    ax.set_xticks(xs)
    ax.set_xticklabels([f"b={b}" for b in bases])
    ax.set_ylim(0, 2.75)
    ax.set_ylabel(r"$(b-1)Z_b(n)/(n-2)$", fontsize=8.6)
    ax.set_title(r"(a) Breaches ($b\leq 3$) vs. selected bases", pad=6, fontsize=9.4)
    ax.grid(axis="y", zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # Diagonal axis-break slashes indicating b=2 bar is clipped at 2.25 (true value 93/9 = 10.33)
    for dy in (-0.06, 0.06):
        ax.plot([-0.31, 0.31], [1.65 + dy - 0.05, 1.65 + dy + 0.05],
                color="white", linewidth=2.2, zorder=6, solid_capstyle="butt")
        ax.plot([-0.31, 0.31], [1.65 + dy - 0.05, 1.65 + dy + 0.05],
                color=CRIMSON, linewidth=0.7, zorder=7)

    ax.set_xlim(-0.78, 6.65)
    ax.set_ylim(0, 2.88)
    ax.text(-0.08, 2.31, "10.33*\n(n=11)", ha="center", va="bottom", fontsize=7.5, color=CRIMSON, fontweight="bold")
    ax.text(1.08, 2.09, "2.06\n(n=2644)", ha="center", va="bottom", fontsize=7.5, color=CRIMSON, fontweight="bold")
    p_br = mpatches.Patch(color=CRIMSON, alpha=0.88, label=r"breach ($b\leq 3$; *clipped)")
    p_eq = mpatches.Patch(color=NAVY, alpha=0.88, label=rf"max $1.00$ ($n\leq {int(VALS['b_ge4_scan_max'])}$)")
    p_ru = mpatches.Patch(color=TEAL, alpha=0.95, label=r"max non-eq. ($n>b^2$)")
    ax.legend(handles=[p_br, p_eq, p_ru], loc="upper right", frameon=True, facecolor="white",
              edgecolor="#CCCCCC", fontsize=7.4, borderpad=0.35, handlelength=1.1)

    # Panel (b): Base-3 excess 2*Z_3(n) + 2 - n on [2100, 2900]
    ax = axes[1]
    ns3 = [n for n in range(2100, 2901) if n % 3 != 0]
    ex3 = [2 * min_z(n, 3) + 2 - n for n in ns3]
    neg_n = [n for n, v in zip(ns3, ex3) if v < 0]
    neg_v = [v for v in ex3 if v < 0]
    pos_n = [n for n, v in zip(ns3, ex3) if v > 0]
    pos_v = [v for v in ex3 if v > 0]

    ax.axhline(0, color=GOLD, linestyle="--", linewidth=1.0, zorder=2)
    ax.scatter(neg_n, neg_v, s=6, color=SLATE, alpha=0.45, edgecolors="none", zorder=3)
    ax.scatter([2188], [0], s=32, color=GOLD, marker="D", edgecolors=NAVY, linewidth=0.6, zorder=5)
    ax.vlines(pos_n, 0, pos_v, color=CRIMSON, linewidth=1.4, zorder=4)
    ax.scatter(pos_n, pos_v, s=26, color=CRIMSON, zorder=5)

    ax.annotate("2188\n($3^7+1$)", xy=(2188, 0), xytext=(2188, 1280),
                fontsize=7.6, color=NAVY, fontweight="bold", ha="center",
                arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8))
    ax.annotate("2362\n(+288)", xy=(2362, 288), xytext=(2395, 1480),
                fontsize=7.6, color=CRIMSON, fontweight="bold", ha="center",
                arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8))
    ax.annotate("2644 (+2790)", xy=(2644, 2790), xytext=(2375, 2940),
                fontsize=7.6, color=CRIMSON, fontweight="bold", ha="center",
                arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8))
    ax.annotate("2812 (+2340)\n$(3^9+1)/7$", xy=(2812, 2340), xytext=(3010, 1950),
                fontsize=7.5, color=CRIMSON, fontweight="bold", ha="center",
                arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8))

    ax.set_xlim(2080, 3220)
    ax.set_ylim(-2950, 3550)
    ax.set_xlabel(r"modulus $n$ ($n\;\mathrm{mod}\;3 \neq 0$)", fontsize=8.6)
    ax.set_ylabel(r"excess $2Z_3(n)+2-n$", fontsize=8.6)
    ax.set_title("(b) First base-3 failures", pad=6, fontsize=9.4)
    ax.grid(True, zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # Panel (c): Right-hand K_3 Cantor gaps at r/7 vs asymptotic cap 1/98
    ax = axes[2]
    rs = [1, 2, 3, 4, 5, 6]
    gap_fracs = [
        (int(VALS[f"b3_k3_r{r}_num"]), int(VALS[f"b3_k3_r{r}_den"])) for r in range(1, 6)
    ] + [(int(VALS["b3_k3_min_gap_num"]), int(VALS["b3_k3_min_gap_den"]))]
    gaps = [num / den for num, den in gap_fracs]
    gap_labels = [f"{num}/{den}" for num, den in gap_fracs]
    cap_den = int(VALS["b3_k3_cap_den"])
    cap = 1 / cap_den
    bar_cols = [NAVY, NAVY, NAVY, TEAL, TEAL, CRIMSON]
    ax.bar(rs, gaps, width=0.56, color=bar_cols, alpha=0.88, zorder=3)
    ax.axhline(cap, color=CRIMSON, linestyle="--", linewidth=1.1, zorder=4)
    ax.set_xlim(0.45, 6.72)
    ax.set_yscale("log")
    ax.set_ylim(0.0045, 1.05)
    ax.set_xticks(rs)
    ax.set_xticklabels([f"{r}/7" for r in rs])
    ax.set_xlabel(r"fraction $r/7$", fontsize=8.6)
    ax.set_ylabel(r"$\inf_{x \in K_3,\, x > r/7} (x - r/7)$", fontsize=8.6)
    ax.set_title(rf"(c) Base-3 $K_3$ gaps vs. cap $1/{cap_den}$", pad=6, fontsize=9.4)
    ax.grid(axis="y", which="major", zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    for r, g, lbl in zip(rs, gaps, gap_labels):
        ax.text(r, g * 1.18, lbl, ha="center", va="bottom", fontsize=7.6, color="#222222", fontweight="bold")
    ax.annotate(
        f"cap 1/{cap_den}\n(< {VALS['b3_k3_cap_hi_5dp']})",
        xy=(5.48, cap),
        xytext=(5.72, 0.38),
        ha="center",
        va="center",
        fontsize=7.4,
        color=CRIMSON,
        fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.20", facecolor="white", edgecolor=CRIMSON, lw=0.7, alpha=0.98),
        arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.9, connectionstyle="arc3,rad=0.06"),
        zorder=7,
    )

    fig.tight_layout(w_pad=1.6)
    fig.savefig(OUT_DIR / "hero_graphic.png", dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def make_ratio_landscape() -> None:
    fig, axes = plt.subplots(1, 2, figsize=(9.6, 2.95), dpi=300)
    fig.patch.set_facecolor("white")

    # Panel (a): Base 4 landscape, 4 < n <= fig_b4_xmax
    ax = axes[0]
    b4_xmax = int(VALS["fig_b4_xmax"])
    ns4 = [n for n in range(5, b4_xmax + 1) if n % 4 != 0]
    win_n, win_r = [], []
    nonwin_n, nonwin_r = [], []
    eq_n, eq_r = [], []
    for n in ns4:
        r = 3 * min_z(n, 4) / (n - 2)
        if is_power_plus_one(n, 4):
            eq_n.append(n)
            eq_r.append(r)
        elif is_window_admissible(4, n):
            win_n.append(n)
            win_r.append(r)
        else:
            nonwin_n.append(n)
            nonwin_r.append(r)

    ax.axvspan(4.5, 64, color=PALE_BLUE, alpha=0.50, zorder=0, label=r"Proved $n < 4^3 = 64$")
    ax.axhline(1.0, color=GOLD, linestyle="--", linewidth=1.1, zorder=2)
    ax.scatter(win_n, win_r, s=9, color=NAVY, alpha=0.52, edgecolors="none", zorder=3, label="Window-admissible (Thm. 4)")
    ax.scatter(nonwin_n, nonwin_r, s=11, color=TEAL, alpha=0.68, marker="^", edgecolors="none", zorder=4, label="Non-window-admissible")
    ax.scatter(eq_n, eq_r, s=42, color=GOLD, marker="D", edgecolors=NAVY, linewidth=0.7, zorder=5, label=r"Exact equality $4^j+1$")

    ax.annotate(r"$n=18$ ($9/16$)", xy=(18, 9 / 16), xytext=(28, 0.72),
                fontsize=7.3, color=NAVY, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8))
    ax.annotate(r"$n=1025$ ($4^5+1$)", xy=(1025, 1.0), xytext=(330, 1.08),
                fontsize=7.3, color="#8A5A00", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#8A5A00", lw=0.8))

    ax.set_xscale("log")
    ax.set_xlim(4.4, 1450)
    ax.set_ylim(-0.02, 1.18)
    ax.set_xlabel(r"modulus $n$ ($n\;\mathrm{mod}\;4 \neq 0$, log scale)")
    ax.set_ylabel(r"normalized ratio $3Z_4(n)/(n-2)$")
    ax.set_title(r"(a) Base-4 bound landscape ($4 < n \leq 1200$)", pad=6)
    ax.grid(True, which="major", zorder=1)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.95,
              edgecolor="#CCCCCC", bbox_to_anchor=(0.99, 0.79))

    # Panel (b): Base 3 vs Base 10 normalized ratio on b < n <= fig_b3_xmax
    ax = axes[1]
    b3_xmax = int(VALS["fig_b3_xmax"])
    ns3 = [n for n in range(4, b3_xmax + 1) if n % 3 != 0]
    r3 = [2 * min_z(n, 3) / (n - 2) for n in ns3]
    ns10 = [n for n in range(11, b3_xmax + 1) if n % 10 != 0]
    r10 = [9 * min_z(n, 10) / (n - 2) for n in ns10]

    n3_ok = [n for n, r in zip(ns3, r3) if r <= 1.0]
    r3_ok = [r for r in r3 if r <= 1.0]
    n3_fail = [n for n, r in zip(ns3, r3) if r > 1.0]
    r3_fail = [r for r in r3 if r > 1.0]

    ax.axhline(1.0, color=GOLD, linestyle="--", linewidth=1.1, zorder=2)
    ax.scatter(n3_ok, r3_ok, s=6, color=SLATE, alpha=0.35, edgecolors="none", zorder=3, label=r"Base 3 ($C(3)$ holds)")
    ax.scatter(ns10, r10, s=7, color=TEAL, alpha=0.45, edgecolors="none", zorder=4, label=r"Base 10 ($C(10)$ holds)")
    ax.scatter(n3_fail, r3_fail, s=38, color=CRIMSON, marker="s", edgecolors="#550000", linewidth=0.6, zorder=6, label=r"Base-3 failures ($2362, 2644, 2812$)")

    ax.annotate("2362 (1.12)", xy=(2362, r3_fail[0]), xytext=(430, 1.24),
                fontsize=7.3, color=CRIMSON, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8))
    ax.annotate("2644 (2.06)", xy=(2644, r3_fail[1]), xytext=(480, 2.02),
                fontsize=7.3, color=CRIMSON, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8))
    ax.annotate("2812 (1.83)", xy=(2812, r3_fail[2]), xytext=(480, 1.66),
                fontsize=7.3, color=CRIMSON, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8))

    ax.set_xscale("log")
    ax.set_xlim(3.5, 3600)
    ax.set_ylim(-0.04, 2.28)
    ax.set_xlabel(r"modulus $n$ ($n\;\mathrm{mod}\;b \neq 0$, log scale)")
    ax.set_ylabel(r"normalized ratio $(b-1)Z_b(n)/(n-2)$")
    ax.set_title(r"(b) Base 3 breaches vs. Base 10 ceiling ($n \leq 3000$)", pad=6)
    ax.grid(True, which="major", zorder=1)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.95, edgecolor="#CCCCCC")

    fig.tight_layout(w_pad=1.8)
    fig.savefig(OUT_DIR / "ratio_landscape.png", dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def make_cantor_obstruction() -> None:
    fig, axes = plt.subplots(1, 2, figsize=(9.6, 2.95), dpi=300)
    fig.patch.set_facecolor("white")

    # Panel (a): K_3 (depths 1..4) and r/7 obstructions
    ax = axes[0]
    y_pos_3 = {1: 3.70, 2: 2.75, 3: 1.80, 4: 0.70}
    for depth, y in y_pos_3.items():
        ivs = cantor_intervals(3, depth)
        for lo, hi in ivs:
            ax.add_patch(mpatches.Rectangle((lo, y - 0.22), hi - lo, 0.44, facecolor=NAVY, edgecolor="none", alpha=0.88, zorder=3))
    ax.set_yticks([y_pos_3[4], y_pos_3[3], y_pos_3[2], y_pos_3[1]])
    ax.set_yticklabels(["depth 4\n(16 cyl.)", "depth 3\n(8 cyl.)", "depth 2\n(4 cyl.)", "depth 1\n(2 cyl.)"])

    for r in range(1, 7):
        x = r / 7.0
        ax.plot([x, x], [0.12, 4.25], color=CRIMSON, linestyle=":", linewidth=0.95, zorder=2)
        ax.scatter([x], [0.12], s=26, color=CRIMSON, marker="^", zorder=5)
        ax.text(x, -0.18, f"{r}/7", ha="center", va="top", fontsize=7.0, color=CRIMSON, fontweight="bold")

    ax.axvspan(0.0, 0.5, color="#FDECEC", alpha=0.65, zorder=0)
    ax.text(0.25, 3.22, r"$[0, \frac{1}{2})$: disjoint from $K_3$" + "\n(blocks $1/7, 2/7, 3/7$)",
            ha="center", va="center", fontsize=7.1, color=CRIMSON, zorder=8,
            bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor=CRIMSON, lw=0.65, alpha=0.98))

    # Highlight the exact right-hand gap [6/7, 47/54] with a clean bracket below depth 4
    x_lo = 6.0 / 7.0
    x_hi = int(VALS["b3_k3_r6_next_num"]) / int(VALS["b3_k3_r6_next_den"])
    y_br = 1.08
    ax.plot([x_lo, x_hi], [y_br, y_br], color=CRIMSON, linewidth=1.5, zorder=7)
    ax.plot([x_lo, x_lo], [y_br - 0.14, y_br + 0.08], color=CRIMSON, linewidth=1.2, zorder=7)
    ax.plot([x_hi, x_hi], [y_br - 0.14, y_br + 0.08], color=CRIMSON, linewidth=1.2, zorder=7)
    ax.annotate(
        rf"$[6/7,\,{VALS['b3_k3_r6_next_num']}/{VALS['b3_k3_r6_next_den']})$ gap "
        rf"${VALS['b3_k3_min_gap_num']}/{VALS['b3_k3_min_gap_den']} > 1/{VALS['b3_k3_cap_den']}$",
        xy=(0.5 * (x_lo + x_hi), y_br + 0.05),
        xytext=(0.40, 1.32),
        fontsize=6.8, color="#6B1010", fontweight="bold", ha="center", va="center", zorder=8,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=CRIMSON, lw=0.65, alpha=0.98),
        arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.85, connectionstyle="arc3,rad=-0.10", zorder=7),
    )

    ax.set_xlim(0.0, 1.02)
    ax.set_ylim(-0.62, 4.25)
    ax.set_xlabel(r"real line $x \in [0, 1]$")
    ax.set_title(r"(a) Base-3 Cantor set $K_3$ ($\dim_H \approx 0.631$): all $r/7$ miss", pad=6)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # Panel (b): K_4 (depths 1..3) and Proposition 13 witnesses
    ax = axes[1]
    y_pos_4 = {1: 3.45, 2: 2.45, 3: 0.65}
    for depth, y in y_pos_4.items():
        ivs = cantor_intervals(4, depth)
        for lo, hi in ivs:
            ax.add_patch(mpatches.Rectangle((lo, y - 0.25), hi - lo, 0.50, facecolor=TEAL, edgecolor="none", alpha=0.88, zorder=3))
    ax.set_yticks([y_pos_4[3], y_pos_4[2], y_pos_4[1]])
    ax.set_yticklabels(["depth 3\n(27 cyl.)", "depth 2\n(9 cyl.)", "depth 1\n(3 cyl.)"])

    ax.axvspan(0.0, 1.0 / 3.0, color="#EEF3F8", alpha=0.70, zorder=0)
    ax.text(1.0 / 6.0, 3.00, r"$[0, \frac{1}{3})$" + "\nempty",
            ha="center", va="center", fontsize=7.2, color=SLATE, zorder=8,
            bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=SLATE, lw=0.65, alpha=0.98))

    x1 = 2 / 5 + 13 / 7680
    x2 = 8 / 13 + 7 / 39936
    # Place both callout boxes in the completely clear corridor y = 1.56 between depth 2 (2.45) and depth 3 (0.65)
    for xw, lbl, xt, yt in [
        (x1, "$2/5 + 13/7680$\n($n=205, k=7$)", 0.27, 1.56),
        (x2, "$8/13 + 7/39{,}936$\n($n=20{,}165, Z_4=593$)", 0.74, 1.56),
    ]:
        ax.axvline(xw, color=GOLD, linestyle="-", linewidth=1.1, zorder=2)
        ax.scatter([xw], [y_pos_4[3]], s=42, color=GOLD, marker="D", edgecolors=NAVY, linewidth=0.7, zorder=6)
        ax.annotate(lbl, xy=(xw, y_pos_4[3] + 0.05), xytext=(xt, yt),
                    fontsize=6.8, color=NAVY, fontweight="bold", ha="center", va="center", zorder=8,
                    bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=GOLD, lw=0.8, alpha=0.98),
                    arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8, zorder=7))

    ax.set_xlim(0.0, 1.02)
    ax.set_ylim(-0.05, 4.05)
    ax.set_xlabel(r"real line $x \in [0, 1]$")
    ax.set_title(r"(b) Base-4 Cantor set $K_4$ ($\dim_H \approx 0.792$): two exact witnesses", pad=6)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    fig.tight_layout(w_pad=1.8)
    fig.savefig(OUT_DIR / "cantor_obstruction.png", dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def main() -> None:
    make_hero()
    make_ratio_landscape()
    make_cantor_obstruction()
    print("Regenerated all 3 polished figures cleanly")


if __name__ == "__main__":
    main()
