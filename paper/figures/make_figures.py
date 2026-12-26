#!/usr/bin/env python3
"""Regenerate all figures for ouroboros-two-window Draft 3."""

from __future__ import annotations

import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
SCRIPTS = (
    'make_hero_ouroboros_two_window.py',
    'make_discovery_architecture.py',
    'make_climb_and_bellman_wall.py',
    'make_carry_automaton_and_slices.py',
    'make_scales_and_finite_shells.py',
)


def main() -> int:
    for script in SCRIPTS:
        subprocess.run([sys.executable, '-B', str(HERE / script)], check=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
