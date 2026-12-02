# relations

Computations for: Theorem 23.3 and Proposition 23.4 (generators and relations); Proposition 24.13 (the extensions at the thirteen pairs).

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `.` | `CHECKS/input_check.py` | `CHECKS/input_check.out` | `CHECKS/input_check.optimized.out` |
| `.` | `CHECKS/formula.py` | `CHECKS/formula.out` | `CHECKS/formula.optimized.out` |
| `.` | `CHECKS/formula.py --controls` | `CHECKS/formula_controls.out`, `CHECKS/formula.normal.run.out` | `CHECKS/formula_controls.optimized.out`, `CHECKS/formula.optimized.run.out` |
| `.` | `CHECKS/table.py --verify CHECKS/table.out` | `CHECKS/table.normal.run.out` | `CHECKS/table.optimized.run.out` |
| `.` | `CHECKS/table.py --controls` | `CHECKS/table_controls.out` | `CHECKS/table_controls.optimized.out` |
| `.` | `CHECKS/subgroups.py --table CHECKS/table.out --controls` | `CHECKS/subgroups.out`, `CHECKS/subgroups.normal.run.out` | `CHECKS/subgroups.optimized.out`, `CHECKS/subgroups.optimized.run.out` |
| `.` | `CHECKS/second_cf.py --verify CHECKS/SECOND-CF_TABLE.json` | `CHECKS/catalog_verify.out` | `CHECKS/catalog_verify.optimized.out` |
| `.` | `CHECKS/second_ext.py --frame` | `CHECKS/frame.out` | `CHECKS/frame.optimized.out` |
| `.` | `CHECKS/second_ext.py --survey 200` | `CHECKS/t2_presentation_13.out` | `CHECKS/t2_presentation_13.optimized.out` |
| `.` | `CHECKS/second_ext.py --compare-earlier` | `CHECKS/earlier_13.out` | `CHECKS/earlier_13.out` |
| `.` | `CHECKS/second_ext.py --nonzero` | `CHECKS/nonzero_weight.out` | `CHECKS/nonzero_weight.optimized.out` |
| `.` | `CHECKS/second_ext.py --controls` | `CHECKS/SECOND-EXT.out` | `CHECKS/SECOND-EXT.optimized.out` |
| `.` | `CHECKS/branch_presentation.py` | `CHECKS/branch_presentation.out`, `CHECKS/branch.normal.run.out` | `CHECKS/branch_presentation.optimized.out`, `CHECKS/branch.optimized.run.out` |
| `.` | `CHECKS/branch_presentation.py --controls` | `CHECKS/branch_presentation_controls.out`, `CHECKS/branch_controls.normal.run.out` | `CHECKS/branch_presentation_controls.optimized.out`, `CHECKS/branch_controls.optimized.run.out` |
| `.` | `CHECKS/unit_cocycle_85.py` | `CHECKS/unit_cocycle_85.expected`, `CHECKS/unit.normal.run.out` | `CHECKS/unit_cocycle_85.expected`, `CHECKS/unit.optimized.run.out` |
| `.` | `CHECKS/independent/cert_weight_zero.py --normal (normal mode), CHECKS/independent/cert_weight_zero.py --optimized (optimized mode)` | `CHECKS/independent/cert_weight_zero.normal.out` | `CHECKS/independent/cert_weight_zero.optimized.out` |
| `.` | `CHECKS/independent/cert_weight_zero.py --controls` | `CHECKS/independent/cert_weight_zero.controls.normal.out` | `CHECKS/independent/cert_weight_zero.controls.optimized.out` |
| `.` | `CHECKS/table.py --limit 80 --mutate` | none | none |
| `.` | `CHECKS/hecke/periods.py` | `CHECKS/hecke/periods.out` | `CHECKS/hecke/periods.optimized.out` |
| `.` | `CHECKS/hecke/periods.py --stable` | `CHECKS/hecke/periods_stable.out`, `CHECKS/hecke/stable.tsv` | `CHECKS/hecke/periods_stable.optimized.out`, `CHECKS/hecke/stable.tsv` |
| `.` | `CHECKS/hecke/roots.py` | `CHECKS/hecke/roots.out` | `CHECKS/hecke/roots.optimized.out` |
| `.` | `CHECKS/hecke/roots.py --mode cosets` | `CHECKS/hecke/roots_cosets.out`, `CHECKS/hecke/roots.tsv` | `CHECKS/hecke/roots_cosets.optimized.out`, `CHECKS/hecke/roots.tsv` |
| `.` | `CHECKS/hecke/roots.py --mode vectors` | `CHECKS/hecke/roots_vectors.tsv`, `CHECKS/hecke/vectors.tsv` | `CHECKS/hecke/roots_vectors.optimized.tsv`, `CHECKS/hecke/vectors.tsv` |
| `.` | `CHECKS/hecke/primary_controls.py` | `CHECKS/hecke/primary_controls.out`, `CHECKS/hecke/primary_controls.replay.out` | `CHECKS/hecke/primary_controls.replay.optimized.out` |
| `.` | `CHECKS/hecke/screen.py` | `CHECKS/hecke/screen.tsv` | `CHECKS/hecke/screen.tsv` |
| `.` | `CHECKS/hecke/transfer.py --level 85 --vectors` | `CHECKS/hecke/transfer_85.normal.out` | `CHECKS/hecke/transfer_85.optimized.out` |
| `.` | `CHECKS/hecke/transfer.py --level 160 --vectors` | `CHECKS/hecke/transfer_160.normal.out` | `CHECKS/hecke/transfer_160.optimized.out` |
| `.` | `CHECKS/hecke/transfer.py` | `CHECKS/hecke/transfer.out` | `CHECKS/hecke/transfer.out` |
| `.` | `CHECKS/hecke/transfer.py --probes --period-slot 1` | `CHECKS/hecke/transfer_alternate.out` | `CHECKS/hecke/transfer_alternate.out` |
| `.` | `CHECKS/hecke/transfer_controls.py` | `CHECKS/hecke/transfer_controls.out` | `CHECKS/hecke/transfer_controls.optimized.out` |
| `.` | `CHECKS/hecke/twists.py --level 170 --vectors` | `CHECKS/hecke/twists_170.normal.out` | `CHECKS/hecke/twists_170.optimized.out` |
| `.` | `CHECKS/hecke/twists.py --level 133 --vectors` | `CHECKS/hecke/twists_133.normal.out` | `CHECKS/hecke/twists_133.optimized.out` |
| `.` | `CHECKS/hecke/twists.py --vectors --probes` | `CHECKS/hecke/twists.out` | `CHECKS/hecke/twists.out` |
| `.` | `CHECKS/hecke/twists.py --vectors --probes --period-slot 1 --higher` | `CHECKS/hecke/twists_alternate.out` | `CHECKS/hecke/twists_alternate.out` |
| `.` | `CHECKS/hecke/twists_controls.py` | `CHECKS/hecke/twists_controls.out` | `CHECKS/hecke/twists_controls.optimized.out` |
| `.` | `CHECKS/hecke/winding_survey.py` | `CHECKS/hecke/winding_survey.normal.out` | `CHECKS/hecke/winding_survey.optimized.out` |
| `.` | `CHECKS/hecke/comparison.py --bound 101` | `CHECKS/hecke/comparison.out`, `CHECKS/hecke/comparison.replay.out` | `CHECKS/hecke/comparison.replay.optimized.out` |
| `.` | `CHECKS/hecke/comparison.py --controls` | `CHECKS/hecke/comparison_controls.out`, `CHECKS/hecke/comparison_controls.replay.out` | `CHECKS/hecke/comparison_controls.replay.optimized.out` |
| `.` | `CHECKS/hecke/windings.py` | `CHECKS/hecke/windings.out`, `CHECKS/hecke/windings.normal.out` | `CHECKS/hecke/windings.optimized.out` |
| `.` | `CHECKS/hecke/windings.py --level 195` | `CHECKS/hecke/windings_195.normal.out` | `CHECKS/hecke/windings_195.optimized.out` |
| `.` | `CHECKS/hecke/windings.py --level 195 --mutate edge` | `CHECKS/hecke/windings_195_edge.normal.out` | `CHECKS/hecke/windings_195_edge.optimized.out` |
| `.` | `CHECKS/hecke/windings.py --level 195 --mutate unsigned` | `CHECKS/hecke/windings_195_unsigned.normal.out` | `CHECKS/hecke/windings_195_unsigned.optimized.out` |
| `.` | `CHECKS/hecke/windings.py --level 80 --mutate inside` | `CHECKS/hecke/windings_80_inside.normal.out` | `CHECKS/hecke/windings_80_inside.optimized.out` |

Two programs of this folder read the data file `data/survey.tsv`.
