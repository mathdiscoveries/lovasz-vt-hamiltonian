#!/usr/bin/env python3
"""Generate the four print-ready (300 DPI) figures for lovasz-vt-hamiltonian.

Self-contained (no external receipt reads) and aligned to the b0e4195 Lean 4
library (34/35 numbered claims, 49/49 compared theorems, 378 verified
declarations). Redraws the result overview at 7.8 x 3.0 in with the
verification scope beside the method table, and shortens the two-panel
envelope and census figures to 3.55 and 3.65 in tall.
"""

# Standard Library
import argparse
import hashlib
import json
import math
import pathlib
import sys
import time

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np


DEFAULT_OUTDIR = pathlib.Path(__file__).resolve().parent

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
DARK_GOLD = '#8C5B00'
AMBER_BG = '#FDF6E7'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
RED = '#A62626'
RED_BG = '#FBEAEA'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'
TEAL = '#2B7A78'
SLATE_BLUE = '#5B8FB9'


def sha256_file(path):
    """Return hex SHA-256 digest of a file."""
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def configure_style():
    """Set crisp, publication-grade matplotlib defaults."""
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': MUTED,
        'axes.linewidth': 0.85,
        'axes.labelcolor': INK,
        'xtick.color': INK,
        'ytick.color': INK,
        'text.color': INK,
        'grid.color': '#D7E0E8',
        'grid.linewidth': 0.65,
        'grid.linestyle': '--',
        'savefig.facecolor': 'white',
        'figure.facecolor': 'white',
    })


def s_elem(k):
    """Refined separator bound s_elem(k)."""
    if k == 3:
        return 9
    if k == 4:
        return 18
    return k * (k + 1)


def ceil_sqrt(m):
    """Exact integer ceiling of sqrt(m)."""
    return 0 if m <= 0 else math.isqrt(m - 1) + 1


def ceil_div(a, b):
    """Exact integer ceiling of a / b."""
    return (a + b - 1) // b


def compute_envelopes(n_max=2500):
    """Compute exact integer Babai, DeVos, and Theorem 6 envelopes."""
    ns = np.arange(3, n_max + 1, dtype=int)
    babai = np.empty_like(ns)
    devos = np.empty_like(ns)
    bnew = np.empty_like(ns)
    knew = np.empty_like(ns)
    for idx, n_val in enumerate(ns):
        n = int(n_val)
        babai[idx] = min(n, ceil_sqrt(3 * n))
        best_n, best_k = n, 0
        best_d = n
        k_lim = min(n + 3, max(25, int(math.isqrt(n)) + 5))
        for k in range(3, k_lim + 1):
            vn = max(ceil_sqrt(k * n), ceil_div(2 * n, s_elem(k)))
            if vn < best_n:
                best_n, best_k = vn, k
            vd = max(ceil_sqrt(k * n), ceil_div(n, k * (k + 1)))
            if vd < best_d:
                best_d = vd
        bnew[idx] = best_n
        knew[idx] = best_k
        devos[idx] = best_d
    return ns, babai, devos, bnew, knew


def make_hero_graphic(outpath, ns, babai, devos, bnew, dpi=300):
    """The illustrated edition scales this graphic from a 6.19 x 1.54 in canvas."""
    fig_w, fig_h = 6.19, 1.54
    fig = plt.figure(figsize=(fig_w, fig_h), dpi=dpi)
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.16, 1.04, 1.04],
        left=0.072, right=0.985, top=0.82, bottom=0.25, wspace=0.34,
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[0, 2])

    # Panel A: Circumference lower-bound curves (n in [3, 1500])
    mask = ns <= 1500
    n_sub = ns[mask]
    curve_law = ((5.0 / 3.0) ** 0.2) * (n_sub ** 0.6)

    ax_a.plot(n_sub, bnew[mask], color=NAVY, lw=1.6, label=r'$B_{\mathrm{new}}$', zorder=4)
    ax_a.plot(n_sub, curve_law, color=GOLD, lw=1.15, ls='--', label=r'$(5/3)^{1/5}n^{3/5}$', zorder=3)
    ax_a.plot(n_sub, devos[mask], color=SLATE_BLUE, lw=1.15, ls='-.', label='DeVos', zorder=2)
    ax_a.plot(n_sub, babai[mask], color=MUTED, lw=1.1, ls=':', label='Babai', zorder=2)

    ax_a.scatter([64], [15], color=GREEN, s=26, edgecolors='white', lw=0.6, zorder=6)
    ax_a.annotate(
        'n=64', xy=(64, 15), xytext=(220, 14),
        fontsize=8.0, fontweight='bold', color=GREEN, va='center',
        arrowprops=dict(arrowstyle='->', color=GREEN, lw=0.9, shrinkA=1, shrinkB=2),
    )
    ax_a.scatter([1125], [75], color=RED, marker='D', s=26, edgecolors='white', lw=0.6, zorder=6)
    ax_a.annotate(
        '(1125,75)', xy=(1125, 75), xytext=(810, 30),
        fontsize=8.0, fontweight='bold', color=RED, va='center',
        arrowprops=dict(arrowstyle='->', color=RED, lw=0.9, shrinkA=1, shrinkB=2),
    )
    ax_a.set_xlim(0, 1520)
    ax_a.set_ylim(0, 118)
    ax_a.set_xticks([0, 500, 1000, 1500])
    ax_a.set_yticks([0, 30, 60, 90])
    ax_a.set_xlabel('Order n', fontsize=8.2, fontweight='bold', labelpad=1.5)
    ax_a.set_ylabel('c(X) LB', fontsize=8.2, fontweight='bold', labelpad=1.5)
    ax_a.set_title('(A) Circumference Bounds', fontsize=8.8, fontweight='bold', color=DARK_NAVY, pad=5)
    ax_a.legend(
        loc='upper left', fontsize=6.9, frameon=True, facecolor='white',
        edgecolor=RULE, framealpha=0.92, borderpad=0.14, labelspacing=0.06,
        handlelength=1.05, handletextpad=0.24,
    )
    ax_a.grid(True, zorder=0)
    ax_a.spines['top'].set_visible(False)
    ax_a.spines['right'].set_visible(False)
    ax_a.tick_params(labelsize=8.0, pad=1.5)

    # Panel B: Truncation (d=3) vs Clique-Replacement Healing (d>=4)
    ax_b.set_xlim(0, 10)
    ax_b.set_ylim(0, 10)
    ax_b.axis('off')
    ax_b.set_title('(B) Connected Clique Healing', fontsize=8.8, fontweight='bold', color=DARK_NAVY, pad=5)

    cards = [
        (7.75, 'T(P10) d=3', 'c/n=27/30', RED_BG, RED),
        (5.30, 'K(B14) br.', 'Non-Ham', RED_BG, RED),
        (2.85, 'K(G17) d=4', '68-cyc', GREEN_BG, GREEN),
        (0.40, 'Conn. VT d≥4', 'All Ham', TINT, NAVY),
    ]
    for y0, left_lbl, badge_lbl, bg, edge in cards:
        box = mpatches.FancyBboxPatch(
            (-0.90, y0), 10.80, 1.92,
            boxstyle='round,pad=0.05,rounding_size=0.35',
            facecolor=bg, edgecolor=edge, linewidth=1.0, zorder=2,
            clip_on=False,
        )
        ax_b.add_patch(box)
        ax_b.text(-0.62, y0 + 0.96, left_lbl, ha='left', va='center',
                  fontsize=8.0, fontweight='bold', color=INK, zorder=3)
        pill = mpatches.FancyBboxPatch(
            (5.55, y0 + 0.28), 4.11, 1.36,
            boxstyle='round,pad=0.04,rounding_size=0.30',
            facecolor=edge, edgecolor='none', zorder=3,
        )
        ax_b.add_patch(pill)
        ax_b.text(7.605, y0 + 0.96, badge_lbl, ha='center', va='center',
                  fontsize=7.0 if '/' in badge_lbl else 7.8,
                  fontweight='bold', color='white', zorder=4)
    ax_b.text(4.5, -1.55, 'd=3 scales 3×; conn. VT d≥4 heals',
              ha='center', va='center', fontsize=8.0, style='italic', color=MUTED, clip_on=False)

    # Panel C: Exact n=15 VT Minimum (all 43 d>=3 graphs; top 5 shown)
    labels_c = ['L(P10)*', 'Ci(1,2)', 'Ci(3,5)', 'Ci(1,5)', 'Ci(1,6)']
    vals_c = [160, 325, 390, 397, 561]
    cols_c = [NAVY, GOLD, '#8A99A8', '#A3B0BC', '#BDC7D0']
    y_pos = np.arange(len(labels_c))
    ax_c.barh(y_pos, vals_c, color=cols_c, height=0.64, edgecolor='none', zorder=3)
    ax_c.set_yticks(y_pos)
    ax_c.set_yticklabels(labels_c, fontsize=8.0)
    ax_c.invert_yaxis()
    ax_c.set_xlim(0, 850)
    ax_c.set_xticks([0, 250, 500])
    ax_c.set_xlabel('Ham. Cycles (43 conn. d≥3)', fontsize=7.8, fontweight='bold', labelpad=1.5, loc='right')
    ax_c.set_title('(C) n=15 Conn. VT (d≥3)', fontsize=8.4, fontweight='bold', color=DARK_NAVY, pad=5, loc='right')
    for idx, val in enumerate(vals_c):
        txt = f'{val} (min)' if idx == 0 else (f'{val}' if idx > 1 else f'{val} (>2×)')
        ax_c.text(
            val + 16, idx, txt, va='center', ha='left', fontsize=8.0,
            fontweight='bold' if idx <= 1 else 'normal',
            color=DARK_NAVY if idx == 0 else (DARK_GOLD if idx == 1 else MUTED),
        )
    ax_c.text(845, 0.02, '*non-Cay.', ha='right', va='center',
              fontsize=7.4, style='italic', color=MUTED)
    ax_c.grid(axis='x', zorder=0)
    ax_c.spines['top'].set_visible(False)
    ax_c.spines['right'].set_visible(False)
    ax_c.tick_params(axis='x', labelsize=8.0, pad=1.5)
    ax_c.tick_params(axis='y', pad=1.5)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (fig_w, fig_h), 'pixels': (int(round(fig_w * dpi)), int(round(fig_h * dpi)))}


def make_discovery_architecture(outpath, dpi=300):
    """Pair each proof method with its result, then identify the census boundary."""
    width, height = 7.8, 3.0
    fig = plt.figure(figsize=(width, height), dpi=dpi)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, width), ylim=(0, height))
    ax.axis('off')

    def label(x, y, content, size=9.8, color=INK, bold=False):
        ax.text(x, y, content, ha='left', va='center', fontsize=size,
                color=color, fontweight='bold' if bold else 'normal')

    split = 5.14
    ax.add_patch(mpatches.Rectangle((0, 2.56), split, 0.40, color=NAVY))
    label(0.10, 2.76, 'Method', 10.4, 'white', True)
    label(2.30, 2.76, 'Consequence', 10.4, 'white', True)
    rows = [
        ('Two-hit separators', '3c⁵ ≥ 5n³'),
        ('Cubic triangle truncation', 'Longest cycle and path orders triple'),
        ('Spanning Eulerian subgraphs', 'Clique healing for connected VT d ≥ 4'),
        ('Hamiltonian path counts', '160 Hamiltonian cycles on L(P₁₀)'),
    ]
    for i, (method, result) in enumerate(rows):
        y = 2.24 - i * 0.62
        if i % 2 == 0:
            ax.add_patch(mpatches.Rectangle((0, y - 0.31), split, 0.62,
                                            facecolor=TINT, edgecolor='none'))
        label(0.10, y, method)
        label(2.30, y, result)
    x0 = split + 0.14
    ax.add_patch(mpatches.Rectangle((x0, 1.30), width - x0 - 0.04, 1.66,
                                    facecolor=TINT, edgecolor='none'))
    label(x0 + 0.10, 2.73, '34/35  Lean kernel', 10.4, NAVY, True)
    label(x0 + 0.10, 2.36, '49/49 compared theorems')
    label(x0 + 0.10, 2.00, '378 declarations')
    label(x0 + 0.10, 1.64, '129 sanity checks')
    ax.add_patch(mpatches.Rectangle((x0, 0.04), width - x0 - 0.04, 1.14,
                                    facecolor='#FCF5DF', edgecolor='none'))
    label(x0 + 0.10, 0.91, '1/35  External certificate', 10.4, DARK_GOLD,
          True)
    label(x0 + 0.10, 0.56, 'Proposition 35 counts 269')
    label(x0 + 0.10, 0.24, 'VT graphs of orders 1 to 15.')
    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (width, height),
            'pixels': (round(width * dpi), round(height * dpi))}


def make_circumference_envelope(outpath, ns, babai, devos, bnew, dpi=300):
    """Figure 2 shows the Theorem 6 envelope, changes of minimizing k, and the fifth-power ratio."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 3.55), dpi=dpi)
    fig.subplots_adjust(left=0.065, right=0.985, top=0.88, bottom=0.145, wspace=0.23)

    m1 = ns <= 550
    n1 = ns[m1]
    law1 = ((5.0 / 3.0) ** 0.2) * (n1 ** 0.6)

    ax1.axvspan(5, 85.5, color='#EBF3FA', alpha=0.65, zorder=0)
    ax1.axvspan(85.5, 414.5, color='#F7F3E8', alpha=0.65, zorder=0)
    ax1.axvspan(414.5, 550, color='#EAF4EE', alpha=0.65, zorder=0)
    for x_tr, lbl in ((86, 'k=3→4\n(n=86)'), (415, 'k=4→5\n(n=415)')):
        ax1.axvline(x_tr, color=RULE, lw=0.9, ls='--', zorder=1)
        ax1.text(x_tr + 7, 1.8, lbl, fontsize=7.9, color=MUTED, va='bottom', ha='left')
    ax1.text(42, 54.0, 'k = 3', fontsize=8.6, fontweight='bold', color=NAVY, ha='center')
    ax1.text(250, 54.0, 'k = 4', fontsize=8.6, fontweight='bold', color=DARK_GOLD, ha='center')
    ax1.text(485, 54.0, 'k = 5', fontsize=8.6, fontweight='bold', color=GREEN, ha='center')

    ax1.plot(n1, bnew[m1], color=NAVY, lw=2.0, label=r'This paper: $B_{\mathrm{new}}(n)$', zorder=4)
    ax1.plot(n1, law1, color=GOLD, lw=1.4, ls='--', label=r'$(5/3)^{1/5} n^{3/5}$', zorder=3)
    ax1.plot(n1, devos[m1], color=SLATE_BLUE, lw=1.5, ls='-.', label=r'DeVos (2023): $B_{\mathrm{DeVos}}(n)$', zorder=3)
    ax1.plot(n1, babai[m1], color=MUTED, lw=1.3, ls=':', label=r'Babai (1979): $\lceil\sqrt{3n}\rceil$', zorder=2)

    ax1.scatter([64], [15], color=GREEN, s=46, edgecolors='white', lw=0.9, zorder=6)
    ax1.annotate(
        r'$B_{\mathrm{new}}$ beats Babai' + '\nn = 64 (15 > 14)',
        xy=(64, 15), xytext=(178, 13.0),
        fontsize=8.2, fontweight='bold', color=GREEN, va='center',
        arrowprops=dict(arrowstyle='->', color=GREEN, lw=1.1),
    )
    ax1.scatter([445], [38], color=RED, s=46, edgecolors='white', lw=0.9, zorder=6)
    ax1.annotate(
        'DeVos beats Babai\nn = 445 (38 > 37)', xy=(445, 38), xytext=(240, 23.5),
        fontsize=8.2, fontweight='bold', color=RED, va='center',
        arrowprops=dict(arrowstyle='->', color=RED, lw=1.1),
    )
    ax1.scatter([10, 28, 30], [9, 27, 27], color=DARK_NAVY, marker='^',
                s=34, zorder=5, label=r'Sporadic $P_{10},\mathrm{Cox}_{28},T(P_{10})$')

    ax1.set_xlim(0, 550)
    ax1.set_ylim(0, 58)
    ax1.set_xlabel('Graph order $n$', fontsize=10.0, fontweight='bold')
    ax1.set_ylabel('Guaranteed circumference lower bound', fontsize=10.0, fontweight='bold')
    ax1.set_title('(a) Finite-$n$ Crossover ($n = 64$ vs. $n = 445$) & $k$-Regimes',
                  fontsize=10.6, fontweight='bold', color=DARK_NAVY, pad=8)
    ax1.legend(loc='upper left', bbox_to_anchor=(0.01, 0.90), fontsize=8.0, frameon=True,
               facecolor='white', edgecolor=RULE, framealpha=0.95)
    ax1.grid(True, zorder=0)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    m2 = ns >= 50
    n2 = ns[m2].astype(float)
    r_new = (bnew[m2].astype(float) ** 5) / (n2 ** 3)
    r_dev = (devos[m2].astype(float) ** 5) / (n2 ** 3)

    ax2.plot(n2, r_new, color=NAVY, lw=1.7, label=r'$B_{\mathrm{new}}(n)^5 / n^3$', zorder=4)
    ax2.plot(n2, r_dev, color=SLATE_BLUE, lw=1.35, ls='-.', label=r'$B_{\mathrm{DeVos}}(n)^5 / n^3$', zorder=3)
    ax2.axhline(5.0 / 3.0, color=GOLD, lw=1.3, ls='--', label=r'Exact floor $5/3 \approx 1.667$', zorder=2)
    ax2.axhline(3.0 / 4.0, color=RED, lw=1.15, ls=':', label=r'DeVos floor $3/4 = 0.750$', zorder=2)

    ax2.scatter([1125], [5.0 / 3.0], color=RED, marker='D', s=52, edgecolors='white', lw=0.9, zorder=6)
    ax2.annotate(
        'Unique equality (k = 5)\nn = 1125, B = 75\n3·75⁵ = 5·1125³',
        xy=(1125, 5.0 / 3.0), xytext=(720, 3.85),
        fontsize=8.1, fontweight='bold', color=RED, va='center',
        bbox=dict(boxstyle='round,pad=0.28', facecolor=RED_BG, edgecolor=RED, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=RED, lw=1.1),
    )
    ax2.scatter([432], [0.75], color=DARK_GOLD, marker='o', s=44, edgecolors='white', lw=0.9, zorder=6)
    ax2.annotate(
        'DeVos touch (k = 3): n = 432, B = 36 (3/4)',
        xy=(432, 0.75), xytext=(880, 0.56),
        fontsize=8.0, fontweight='bold', color=DARK_GOLD, va='center',
        arrowprops=dict(arrowstyle='->', color=DARK_GOLD, lw=1.0),
    )
    for xc, lbl, dx, dy in ((415, 'k=5', -10, 0.28), (1366, 'k=6', 45, 0.16)):
        idx_c = int(xc - 50)
        ax2.scatter([xc], [r_new[idx_c]], color=TEAL, s=26, zorder=5)
        ax2.text(xc + dx, r_new[idx_c] + dy, lbl, fontsize=8.0, fontweight='bold',
                 color=TEAL, ha='center', va='bottom')

    ax2.set_xlim(50, 2520)
    ax2.set_ylim(0.42, 4.78)
    ax2.set_xlabel('Graph order $n$', fontsize=10.0, fontweight='bold')
    ax2.set_ylabel(r'Normalized fifth-power ratio $B(n)^5 / n^3$', fontsize=10.0, fontweight='bold')
    ax2.set_title(r'(b) Fifth-Power Tightness: $5/3$ vs. $3/4$ ($20/9\times$ Gain)',
                  fontsize=10.6, fontweight='bold', color=DARK_NAVY, pad=8)
    ax2.legend(loc='upper right', fontsize=8.0, frameon=True, facecolor='white', edgecolor=RULE)
    ax2.grid(True, zorder=0)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (11.2, 3.55), 'pixels': (int(11.2 * dpi), int(3.55 * dpi))}


def make_extremals_census(outpath, dpi=300):
    """Figure 3: n=15 4-regular VT extremal spectrum and all 6 non-Cayley VT profiles."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 3.65), dpi=dpi)
    fig.subplots_adjust(left=0.11, right=0.98, top=0.87, bottom=0.15, wspace=0.31)

    labels_a = [
        'L(Petersen)*\n(non-Cayley)',
        'Ci₁₅(1, 2)\n(Cayley #2)',
        'Ci₁₅(3, 5)\n(C₅ □ C₃)',
        'Ci₁₅(1, 5)',
        'Ci₁₅(1, 6)',
        'Ci₁₅(1, 4)',
        'Ci₁₅(1, 3)',
    ]
    vals_a = [160, 325, 390, 397, 561, 568, 866]
    cols_a = [NAVY, GOLD, SLATE_BLUE, '#7A9CB8', '#8FAAC2', '#A4B9CC', '#BAC9D6']
    ya = np.arange(len(labels_a))
    ax1.barh(ya, vals_a, color=cols_a, height=0.64, edgecolor='none', zorder=3)
    ax1.set_yticks(ya)
    ax1.set_yticklabels(labels_a, fontsize=8.4)
    ax1.invert_yaxis()
    ax1.set_xlim(0, 1080)
    ax1.set_xlabel('Exact undirected Hamiltonian cycles', fontsize=9.8, fontweight='bold')
    ax1.set_title('(a) All 7 Connected 4-Regular VT Graphs at $n = 15$',
                  fontsize=10.4, fontweight='bold', color=DARK_NAVY, pad=8)

    for idx, val in enumerate(vals_a):
        note = '  (= 2·32 + 4·24)' if idx == 0 else ('  (2.03× min)' if idx == 1 else '')
        ax1.text(
            val + 14, idx, f'{val}{note}', va='center', ha='left', fontsize=8.3,
            fontweight='bold' if idx <= 1 else 'normal',
            color=DARK_NAVY if idx == 0 else (DARK_GOLD if idx == 1 else INK),
        )
    ax1.text(
        1060, 2.55,
        'All 36 denser VT graphs\nat n = 15 (d ≥ 6) have\n≥ 115,185 cycles',
        ha='right', va='center', fontsize=8.0, style='italic', color=MUTED,
        bbox=dict(boxstyle='round,pad=0.32', facecolor=PANEL, edgecolor=RULE, lw=0.75),
    )
    ax1.grid(axis='x', zorder=0)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    names_b = [
        'P₁₀\n10v, d=3',
        'L(K₅)\n10v, d=6',
        'L(P₁₀)\n15v, d=4',
        'KG(6,2)\n15v, d=6',
        'L(K₆)\n15v, d=8',
        'comp(L(P₁₀))\n15v, d=10',
    ]
    cycs_b = [0, 3216, 160, 155328, 9748992, 287165096]
    paths_b = [0, 1040, 80, 49488, 2437248, 56447844]
    xb = np.arange(len(names_b), dtype=float)

    pos_x = xb[1:]
    pos_c = cycs_b[1:]
    pos_p = paths_b[1:]

    y_floor = 20.0
    dx = 0.14
    ax2.vlines(pos_x - dx, y_floor, pos_c, color=NAVY, lw=2.2, alpha=0.85, zorder=3)
    ax2.vlines(pos_x + dx, y_floor, pos_p, color=GOLD, lw=2.2, alpha=0.85, zorder=3)
    ax2.scatter(pos_x - dx, pos_c, color=NAVY, marker='o', s=54, edgecolors='white', lw=0.7,
                label='Undirected Ham. cycles', zorder=5)
    ax2.scatter(pos_x + dx, pos_p, color=GOLD, marker='s', s=46, edgecolors='white', lw=0.7,
                label=r'Min $0 \to u$ Ham. paths ($u \neq 0$)', zorder=5)
    ax2.set_yscale('log')

    c_strs = ['3,216', '160', '155,328', '9.75M', '287.2M']
    p_strs = ['1,040', '80', '49,488', '2.44M', '56.4M']
    for idx_p, (xi, ci, pi) in enumerate(zip(pos_x, pos_c, pos_p)):
        ax2.text(xi - dx - 0.02, ci * 1.48, c_strs[idx_p], ha='center', va='bottom',
                 fontsize=7.7, fontweight='bold', color=DARK_NAVY)
        if idx_p == 0:
            ax2.text(xi + dx + 0.02, pi * 1.55, p_strs[idx_p], ha='center', va='bottom',
                     fontsize=7.4, fontweight='bold', color=DARK_GOLD)
        elif idx_p == 4:
            ax2.text(xi + dx + 0.04, pi * 1.55, p_strs[idx_p], ha='center', va='bottom',
                     fontsize=7.5, fontweight='bold', color=DARK_GOLD)
        elif idx_p == 1:
            ax2.text(xi + dx + 0.10, pi, p_strs[idx_p], ha='left', va='center',
                     fontsize=7.6, fontweight='bold', color=DARK_GOLD)
        else:
            ax2.text(xi + dx + 0.09, pi * 0.72, p_strs[idx_p], ha='left', va='top',
                     fontsize=7.5, fontweight='bold', color=DARK_GOLD)

    ax2.axvline(1.5, color=RULE, lw=1.0, ls='--', zorder=2)
    ax2.text(1.0, 2.2e9, 'n = 10', ha='center', va='top', fontsize=8.1, fontweight='bold', color=MUTED)
    ax2.text(3.5, 2.2e9, 'n = 15 (4 non-Cayley VT)', ha='center', va='top',
             fontsize=8.1, fontweight='bold', color=MUTED)

    ax2.axvspan(-0.52, 0.48, color=RED_BG, alpha=0.85, zorder=1)
    ax2.axvline(0.48, color=RED, lw=1.0, ls=':', zorder=2)
    ax2.text(
        -0.02, 2.6e4,
        'P₁₀\n0 cycles\n0 min paths\n(6/9 ends)\nSole H*\nexception',
        ha='center', va='center', fontsize=7.8, fontweight='bold', color=RED,
        bbox=dict(boxstyle='round,pad=0.30', facecolor='white', edgecolor=RED, lw=0.9),
        zorder=5,
    )

    ax2.set_xticks(xb)
    ax2.set_xticklabels(names_b, fontsize=7.8)
    ax2.set_xlim(-0.55, 5.55)
    ax2.set_ylim(y_floor, 4.5e9)
    ax2.set_ylabel('Exact integer count (log scale, $c > 0$)', fontsize=9.8, fontweight='bold')
    ax2.set_title(r'(b) All 6 Non-Cayley VT Graphs ($n \leq 15$; $269$ Total VT)',
                  fontsize=10.4, fontweight='bold', color=DARK_NAVY, pad=8)
    ax2.legend(loc='lower right', fontsize=8.0, frameon=True, facecolor='white', edgecolor=RULE)
    ax2.grid(True, which='major', axis='y', zorder=0)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (11.2, 3.65), 'pixels': (int(11.2 * dpi), int(3.65 * dpi))}


def build_parser():
    """Build CLI parser with single-letter aliases on every option."""
    parser = argparse.ArgumentParser(
        description='Generate all 4 figures (300 DPI) for lovasz-vt-hamiltonian.'
    )
    parser.add_argument(
        '-o', '--outdir',
        default=str(DEFAULT_OUTDIR),
        help='Output directory for figure PNGs.',
    )
    parser.add_argument(
        '-d', '--dpi',
        type=int,
        default=300,
        help='Output DPI for generated PNG figures (default: 300).',
    )
    return parser


def main(argv=None):
    """CLI entrypoint."""
    parser = build_parser()
    args = parser.parse_args(argv)
    t0 = time.process_time()

    configure_style()
    outdir = pathlib.Path(args.outdir).resolve()
    outdir.mkdir(parents=True, exist_ok=True)
    ns, babai, devos, bnew, _ = compute_envelopes(2500)

    specs = [
        ('hero.png', make_hero_graphic(outdir / 'hero.png', ns, babai, devos, bnew, dpi=args.dpi)),
        ('discovery_architecture.png', make_discovery_architecture(
            outdir / 'discovery_architecture.png', dpi=args.dpi)),
        ('circumference_envelope.png', make_circumference_envelope(
            outdir / 'circumference_envelope.png', ns, babai, devos, bnew, dpi=args.dpi)),
        ('extremals_census.png', make_extremals_census(
            outdir / 'extremals_census.png', dpi=args.dpi)),
    ]
    cpu_s = time.process_time() - t0
    lines = ['=== Lovasz VT Hamiltonian Figure Receipt ===', f'dpi: {args.dpi}']
    for fname, meta in specs:
        lines.append(f'{fname}: sha256={sha256_file(outdir / fname)} meta={json.dumps(meta)}')
    lines.append(f'figures_cpu_seconds: {cpu_s:.3f}')
    out = '\n'.join(lines) + '\n'
    (outdir / 'figures.out').write_text(out, encoding='utf-8')
    sys.stdout.write(out)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
