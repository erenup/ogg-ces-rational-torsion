# presentation

Computations for: Theorem 21.2 and Proposition 21.5 (the finite presentation); its evaluation at the pairs with level from 5 to 200 in Proposition 24.10; Proposition 24.12.

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `.` | `CHECKS/formula.py` | `CHECKS/formula.out` | `CHECKS/formula.optimized.out` |
| `.` | `CHECKS/formula.py --controls` | `CHECKS/formula_controls.out` | `CHECKS/formula_controls.optimized.out` |
| `.` | `CHECKS/formula.py --level 80 --generators 3 13` | none | none |
| `.` | `CHECKS/table.py --verify CHECKS/table.out` | none | none |
| `.` | `CHECKS/table.py --controls` | none | none |
| `.` | `CHECKS/subgroups.py --table CHECKS/table.out --controls` | `CHECKS/subgroups.out` | `CHECKS/subgroups.optimized.out` |
| `.` | `CHECKS/unit_cocycle_85.py` | `CHECKS/unit_cocycle_85.expected` | `CHECKS/unit_cocycle_85.expected` |
