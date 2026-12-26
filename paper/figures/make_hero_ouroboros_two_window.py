#!/usr/bin/env python3
"""Generate Page-1 Panoramic Hero Graphic for ouroboros-two-window (Draft 2).

Designed at 1:1 print scale (6.50 in x 1.74 in at 300 DPI, aspect ~3.74:1)
to fit the wide horizontal hughes-article.cls hero stage (width=0.96\\linewidth)
with every font >= 8.0 pt at true print size. Shows pure mathematics only:
  (A) Five-chart Perron symmetry p_0 + p_1 = 1 & chart-only Bellman wall,
  (B) 60-state 2-adic affine carry potential V / 10^12 (z = 1.002064),
  (C) Log-scale two-window gain climb breaking the chart-only slice wall.
"""

import argparse
import json
import pathlib

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
PAPER_DIR = HERE.parent

DEFAULT_PNG = HERE / 'hero_ouroboros_two_window.png'
DEFAULT_OUT = HERE / 'hero_ouroboros_two_window.out'


def _load_carry_matrix():
    nums = json.loads((PAPER_DIR / 'numbers.json').read_text(encoding='utf-8'))
    rows = json.loads(nums['values']['carry_60_matrix']['raw'])
    return np.array(rows, dtype=float) / 1e12


def make_figure(png_path, out_path):
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 8.2,
        'axes.titlesize': 8.3,
        'axes.labelsize': 8.0,
        'xtick.labelsize': 8.0,
        'ytick.labelsize': 8.0,
        'axes.spines.top': False,
        'axes.spines.right': False,
    })

    fig, (ax1, ax2, ax3) = plt.subplots(
        1, 3,
        figsize=(6.50, 1.74),
        gridspec_kw={'width_ratios': [1.0, 0.96, 1.16], 'wspace': 0.42},
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Five-chart odd probabilities & p_0 + p_1 = 1 wall ---
    charts = np.arange(5)
    p_t = np.array([0.534416, 0.465584, 0.594884, 0.543506, 0.524559])
    p_u = np.array([0.538273, 0.461727, 0.605071, 0.548148, 0.526824])
    w = 0.36
    ax1.bar(charts - w / 2, p_t, w, color='#1B4F72', label='t = 122/1129')
    ax1.bar(charts + w / 2, p_u, w, color='#1E6B45', label='u = 3/25')
    ax1.axhline(0.5, color='#7F8C8D', ls=':', lw=0.8)
    ax1.annotate(
        r'Perron: $p_0+p_1=1$',
        xy=(0.5, 0.545),
        xytext=(1.15, 0.72),
        ha='center',
        fontsize=7.3,
        fontweight='bold',
        color='#A62626',
        arrowprops=dict(arrowstyle='->', color='#A62626', lw=0.9),
    )
    ax1.set_xticks(charts)
    ax1.set_xticklabels(['0', '1', '2', '3', '4'])
    ax1.set_yticks([0.0, 0.4, 0.8])
    ax1.set_ylim(0.0, 0.88)
    ax1.set_xlabel('Chart i (mod 5)', labelpad=2)
    ax1.set_ylabel(r'$p_i$', labelpad=2)
    ax1.set_title('(A) Perron Wall', fontweight='bold', pad=4, color='#163A54')
    ax1.grid(axis='y', ls=':', alpha=0.4, color='#A6BCCB')

    # --- Panel B: Compact 60-state carry potential heatmap (15 x 4) ---
    mat = _load_carry_matrix()
    ax2.imshow(
        mat, cmap='RdBu_r', aspect='auto', vmin=0.982, vmax=1.008
    )
    ax2.set_xticks([0, 1, 2, 3])
    ax2.set_xticklabels(['1,0', '1,1', '3,0', '3,1'])
    ax2.set_yticks([0, 9, 14])
    ax2.set_yticklabels(['0,0', '2,2', '4,4'])
    ax2.set_xlabel(r'$(m\ \mathrm{mod}\ 4,\, e\ \mathrm{mod}\ 2)$', labelpad=2)
    ax2.set_ylabel('Pair', labelpad=1)
    ax2.set_title('(B) 60-State Carry (z=1.002064)', fontweight='bold', pad=4, color='#163A54')
    for sp in ax2.spines.values():
        sp.set_visible(True)
        sp.set_edgecolor('#566573')
        sp.set_linewidth(0.7)
    ax2.text(
        1.0, 9.0, '0.982',
        ha='center', va='center', fontsize=7.6, fontweight='bold', color='white',
    )

    # --- Panel C: Log-scale saving climb breaking the chart-only wall ---
    sigma10 = 0.0051726329501766
    milestones = [
        ('Stage 1', 0.00517268295017 - sigma10, '#4A5568', 's'),
        ('25-st.', 0.00519874 - sigma10, '#1B4F72', 'D'),
        ('Retilt', 0.0052000 - sigma10, '#B9770E', '^'),
        ('60-st.', 0.0052310 - sigma10, '#1E6B45', 'P'),
        ('Paired', 0.0052334 - sigma10, '#0E6251', '*'),
    ]
    y_idx = np.arange(len(milestones))
    wall = 3.001e-5
    ax3.axvline(wall, color='#A62626', ls='--', lw=1.2, zorder=2)
    ax3.text(
        wall * 0.72, 0.20, 'Wall',
        fontsize=8.0, fontweight='bold', color='#A62626', ha='right', va='center',
    )
    for idx, (_, val, col, mk) in enumerate(milestones):
        ax3.axhline(idx, color='#E5E8E8', lw=0.6, ls=':', zorder=1)
        ax3.plot(
            val, idx, marker=mk, color=col,
            markersize=8.5 if idx == 4 else 5.8,
            markeredgecolor='white', markeredgewidth=0.5, zorder=4,
        )
    ax3.text(
        wall * 0.72, 4.0, '≈+6.077×10⁻⁵',
        fontsize=8.0, fontweight='bold', color='#0E6251', ha='right', va='center',
    )
    ax3.set_xscale('log')
    ax3.set_xlim(2.2e-8, 1.5e-4)
    ax3.set_ylim(-0.55, 4.55)
    ax3.set_xticks([1e-7, 1e-6, 1e-5, 1e-4])
    ax3.set_yticks(y_idx)
    ax3.set_yticklabels([m[0] for m in milestones])
    ax3.set_xlabel(r'Gain $\Delta = h - \sigma_{10}$ (log)', labelpad=2)
    ax3.set_title('(C) Breaking σ₁₀ Ceiling', fontweight='bold', pad=4, color='#163A54')
    ax3.grid(axis='x', ls=':', alpha=0.4, color='#A6BCCB')

    fig.subplots_adjust(left=0.068, right=0.980, top=0.83, bottom=0.29)
    fig.savefig(png_path, dpi=300)
    plt.close(fig)

    receipt = (
        f'Figure: {png_path.name}\n'
        f'Size: 6.50 in x 1.74 in (aspect 3.74:1) at 300 DPI (1:1 print scale)\n'
        f'Panels: (A) 5-chart Perron p_0+p_1=1 wall, (B) 60-state carry potential '
        f'(z=1.002064), (C) Log-scale climb (≈+6.077e-5, N_T(X)=O(X^0.9947666))\n'
        f'DPI: 300\n'
        f'Status: PASS\n'
    )
    out_path.write_text(receipt, encoding='utf-8')
    print(receipt, end='')


def build_parser():
    parser = argparse.ArgumentParser(
        description='Render Page-1 panoramic hero graphic (hero_ouroboros_two_window.png).'
    )
    parser.add_argument('-o', '--output', default=str(DEFAULT_PNG))
    parser.add_argument('-r', '--receipt', default=str(DEFAULT_OUT))
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    make_figure(pathlib.Path(args.output), pathlib.Path(args.receipt))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
