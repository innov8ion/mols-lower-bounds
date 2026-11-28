# Data: Rosin (2026)

The files `mols_NNN_MM.txt` and `mols_NNN_MM.txt.gz` (m MOLS of order n) are copied from
https://github.com/Constructive-Codes/MOLS at commit `8fd0ea0f22c29b60b9c7c7a694bc9ae594e0af05`,
the data for C. D. Rosin, *Improved Lower Bounds for Mutually Orthogonal Latin Squares (MOLS) at
33 Orders*, arXiv:2611.16299 (2026). The constructions were found by GPT-6 Astra. The data is
MIT-licensed; see `LICENSE` in this folder.

- The 14 orders below 100 are stored decompressed (`.txt`), otherwise unchanged.
- The 19 orders from 144 to 494 are stored as published (`.txt.gz`); each file's git blob hash
  matches the source repository's.

`gen/emit.py` packs all 33 into `MolsBounds/Data/`, and the Lean kernel re-checks every square and
every pair; nothing in the data or the generator is trusted.
