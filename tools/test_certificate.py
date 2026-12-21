#!/usr/bin/env python3
"""Replay both exact small instances using only Python's standard library."""
from pathlib import Path
import hashlib, json, subprocess, sys
a=Path(__file__).resolve().parents[1]/'audit/dual'
for script,golden in [('dual.py','resultats.json'),('binaire.py','binaire.json'),('regrouper.py','groupements.json')]:
    raw=subprocess.check_output([sys.executable,'-B',script],cwd=a)
    if json.loads(raw)!=json.loads((a/golden).read_bytes()):raise ValueError(golden)
    print(script,'matches',golden,hashlib.sha256(raw).hexdigest())
print('The nine-row functional, the independently eliminated systems and the identity control passed.')
