# Numerical checks

Scripts behind the statements in the main README. They need Python 3 with
[cypari2](https://github.com/sagemath/cypari2) (PARI/GP).

| File | What it does |
|---|---|
| `check_24cell.py` | Tests rule 1 on every prime below 400,000 that splits completely in M (conductor 163), then the general statement on every cyclic cubic field of conductor below 6,000 in the clean case, 100 primes per field. The sign is computed without the quartic field, from the narrow class group of a sextic subfield of M. |
| `survey_6000.json` | The resulting table: 95 cubic fields with 2-class group (2,2), of which 85 are in the clean case. |
| `recheck_census.py` | Recomputes Astra's two lists of primes below 10⁸ and checks every saved generator. |
