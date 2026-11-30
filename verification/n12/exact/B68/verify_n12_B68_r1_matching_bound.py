#!/usr/bin/env python3
"""Compatibility entry point for the corrected supported proof; legacy filename retained."""
from pathlib import Path
import runpy

if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    runpy.run_path(str(root / "supported_verification.py"), run_name="__main__")
