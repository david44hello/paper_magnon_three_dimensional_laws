#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

cd "$(dirname "$0")/.."

echo "[1/4] Static audit..."
python3 scripts/audit.py

echo "[2/4] Building MagnonLaws, RegistryChallenge, RegistrySolution..."
lake build MagnonLaws RegistryChallenge RegistrySolution

echo "[3/4] Checking axioms via PrintAxioms.lean..."
lake env lean PrintAxioms.lean

echo "[4/4] Running comparator..."
lake --no-cache comparator --paranoid

echo "ALL CHECKS PASSED."
