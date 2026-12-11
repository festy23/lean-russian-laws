"""Locate production Lean modules inside the chapter directories."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "constituion-rf"


def model_path(stem):
    path, = SOURCES.glob(f"*/{stem}.lean")
    return path
