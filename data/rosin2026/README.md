# Data: Rosin (2026)

The files `mols_NNN_MM.txt` (m MOLS of order n) are copied unchanged, after decompression, from
https://github.com/Constructive-Codes/MOLS at commit `8fd0ea0f22c29b60b9c7c7a694bc9ae594e0af05`,
the data for C. D. Rosin, *Improved Lower Bounds for Mutually Orthogonal Latin Squares (MOLS) at
33 Orders*, arXiv:2611.16299 (2026). The constructions were found by GPT-6 Astra. The data is
MIT-licensed; see `LICENSE` in this folder.

Only the 14 orders below 100 are included. `gen/emit.py` packs them into `MolsBounds/Data/`, and
the Lean kernel re-checks every square and every pair; nothing in the data or the generator is
trusted.
