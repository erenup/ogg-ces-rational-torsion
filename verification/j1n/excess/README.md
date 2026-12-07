# excess

Computations for: Theorems 25.1, 25.3, 25.5 and 25.6; Proposition 25.7 (the pairs computed); the weight images at level $1729$ for the eight subgroups with $c=1$ (`CHECKS/c1729.py`).

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `.` | `CHECKS/replay.py list` | none | none |
| `.` | `CHECKS/replay.py sample` | none | none |
| `.` | `CHECKS/replay.py refusals` | none | none |
| `.` | `CHECKS/principal.py` | `CHECKS/outputs/principal.normal.tsv` | `CHECKS/outputs/principal.optimized.tsv` |
| `.` | `CHECKS/principal.py --extended` | `CHECKS/outputs/principal.extended.normal.tsv` | `CHECKS/outputs/principal.extended.optimized.tsv` |
| `.` | `CHECKS/principal.py --zero` | `CHECKS/outputs/principal.zero.normal.tsv` | `CHECKS/outputs/principal.zero.optimized.tsv` |
| `.` | `CHECKS/principal.py --controls` | `CHECKS/outputs/principal.controls.normal.out` | `CHECKS/outputs/principal.controls.optimized.out` |
| `.` | `CHECKS/compact_control.py` | `CHECKS/outputs/compact_control.normal.out` | `CHECKS/outputs/compact_control.optimized.out` |
| `.` | `CHECKS/loops/winding_survey.py` | `CHECKS/outputs/loop_survey.normal.out` | `CHECKS/outputs/loop_survey.optimized.out` |
| `.` | `CHECKS/loops/windings.py --level 195` | `CHECKS/outputs/loop_195.normal.out` | `CHECKS/outputs/loop_195.optimized.out` |
| `.` | `CHECKS/coboundary.py` | `CHECKS/outputs/coboundary.normal.tsv` | `CHECKS/outputs/coboundary.optimized.tsv` |
| `.` | `CHECKS/coboundary.py --controls` | `CHECKS/outputs/coboundary.controls.normal.out` | `CHECKS/outputs/coboundary.controls.optimized.out` |
| `.` | `CHECKS/weyl_incidence.py` | `CHECKS/outputs/weyl_incidence.normal.out` | `CHECKS/outputs/weyl_incidence.optimized.out` |
| `.` | `CHECKS/weyl_overlap.py` | `CHECKS/outputs/weyl_overlap.normal.out` | `CHECKS/outputs/weyl_overlap.optimized.out` |
| `.` | `CHECKS/norm.py` | `CHECKS/outputs/norm.normal.out` | `CHECKS/outputs/norm.optimized.out` |
| `.` | `CHECKS/primary_data.py` | `CHECKS/outputs/primary_data.normal.out` | `CHECKS/outputs/primary_data.optimized.out` |
| `.` | `CHECKS/carry.py` | `CHECKS/outputs/carry.normal.tsv` | `CHECKS/outputs/carry.optimized.tsv` |
| `.` | `CHECKS/binary_pairs.py` | `CHECKS/outputs/binary_pairs.normal.out` | `CHECKS/outputs/binary_pairs.optimized.out` |
| `.` | `CHECKS/support.py` | `CHECKS/outputs/support.normal.out` | `CHECKS/outputs/support.optimized.out` |
| `.` | `CHECKS/support.py --reverse` | `CHECKS/outputs/support.reverse.normal.out` | `CHECKS/outputs/support.reverse.optimized.out` |
| `.` | `CHECKS/dual_support.py` | `CHECKS/outputs/dual_support.normal.out` | `CHECKS/outputs/dual_support.optimized.out` |
| `.` | `CHECKS/dual_support.py --controls` | `CHECKS/outputs/dual_support.controls.normal.out` | `CHECKS/outputs/dual_support.controls.optimized.out` |
| `.` | `CHECKS/support_rows.py` | `CHECKS/outputs/support_rows.normal.out` | `CHECKS/outputs/support_rows.optimized.out` |
| `.` | `CHECKS/strata.py` | `CHECKS/outputs/strata.normal.out` | `CHECKS/outputs/strata.optimized.out` |
| `.` | `CHECKS/resonance.py` | `CHECKS/outputs/resonance.normal.out` | `CHECKS/outputs/resonance.optimized.out` |
| `.` | `CHECKS/transfer_coh.py` | `CHECKS/outputs/transfer_coh.normal.out` | `CHECKS/outputs/transfer_coh.optimized.out` |
| `.` | `CHECKS/transfer_four.py` | `CHECKS/outputs/transfer_four.normal.out` | `CHECKS/outputs/transfer_four.optimized.out` |
| `.` | `CHECKS/restricted.py` | `CHECKS/outputs/restricted.normal.out` | `CHECKS/outputs/restricted.optimized.out` |
| `.` | `CHECKS/vertical.py` | `CHECKS/outputs/vertical.normal.out` | `CHECKS/outputs/vertical.optimized.out` |
| `.` | `CHECKS/vertical.py --controls` | `CHECKS/outputs/vertical.controls.normal.out` | `CHECKS/outputs/vertical.controls.optimized.out` |
| `.` | `CHECKS/phase.py` | `CHECKS/outputs/phase.normal.out` | `CHECKS/outputs/phase.optimized.out` |
| `.` | `CHECKS/phase.py --controls` | `CHECKS/outputs/phase.controls.normal.out` | `CHECKS/outputs/phase.controls.optimized.out` |
| `.` | `CHECKS/socle.py --controls` | `CHECKS/outputs/socle.controls.normal.out` | `CHECKS/outputs/socle.controls.optimized.out` |
| `.` | `CHECKS/socle.py --level 33 --prime 2 --adjoin 2` | `CHECKS/outputs/socle.direct.normal.out` | `CHECKS/outputs/socle.direct.optimized.out` |
| `.` | `CHECKS/winding.py` | `CHECKS/outputs/winding.normal.out` | `CHECKS/outputs/winding.optimized.out` |
| `.` | `CHECKS/winding.py --level 80 --prime 2 --adjoin 3 13` | `CHECKS/outputs/winding.direct.normal.out` | `CHECKS/outputs/winding.direct.optimized.out` |
| `.` | `CHECKS/compact_rows.py` | `CHECKS/outputs/compact_rows.normal.out` | `CHECKS/outputs/compact_rows.optimized.out` |
| `.` | `CHECKS/ternary.py` | `CHECKS/outputs/ternary.normal.out` | `CHECKS/outputs/ternary.optimized.out` |
| `.` | `CHECKS/eta_character.py` | `CHECKS/outputs/eta_character.normal.out` | `CHECKS/outputs/eta_character.optimized.out` |
| `.` | `CHECKS/orbital_index.py` | `CHECKS/outputs/orbital_index.normal.tsv` | `CHECKS/outputs/orbital_index.optimized.tsv` |
| `.` | `CHECKS/orbital_index.py --extended` | `CHECKS/outputs/orbital_index.extended.normal.tsv` | `CHECKS/outputs/orbital_index.extended.optimized.tsv` |
| `.` | `CHECKS/orbital_index.py --controls` | `CHECKS/outputs/orbital_index.controls.normal.out` | `CHECKS/outputs/orbital_index.controls.optimized.out` |
| `.` | `CHECKS/second_method.py 1729` | `CHECKS/outputs/second_method.1729.normal.out` | `CHECKS/outputs/second_method.1729.optimized.out` |
| `.` | `CHECKS/second_method.py 1729 list` | `CHECKS/outputs/second_method.1729.list.normal.out` | `CHECKS/outputs/second_method.1729.list.optimized.out` |
| `.` | `CHECKS/second_method.py controls` | `CHECKS/outputs/second_method.controls.normal.out` | `CHECKS/outputs/second_method.controls.optimized.out` |
| `.` | `CHECKS/c1729.py` | `CHECKS/outputs/c1729.normal.out` | `CHECKS/outputs/c1729.optimized.out` |
| `.` | `CHECKS/c1729.py --mutate keep-roots` | `CHECKS/outputs/c1729_roots.normal.out` | `CHECKS/outputs/c1729_roots.optimized.out` |
| `.` | `CHECKS/c1729.py --mutate frobenius` | `CHECKS/outputs/c1729_frobenius.normal.out` | `CHECKS/outputs/c1729_frobenius.optimized.out` |
| `.` | `CHECKS/row_generators.py` | `CHECKS/outputs/row_generators.normal.out` | `CHECKS/outputs/row_generators.optimized.out` |
| `.` | `CHECKS/loops/windings.py --level 195 --mutate edge` | `CHECKS/outputs/loop_195_edge.normal.out` | `CHECKS/outputs/loop_195_edge.optimized.out` |
| `.` | `CHECKS/loops/windings.py --level 195 --mutate unsigned` | `CHECKS/outputs/loop_195_unsigned.normal.out` | `CHECKS/outputs/loop_195_unsigned.optimized.out` |
| `.` | `CHECKS/loops/windings.py --level 80 --mutate inside` | `CHECKS/outputs/loop_80_inside.normal.out` | `CHECKS/outputs/loop_80_inside.optimized.out` |
| `.` | `CHECKS/restricted.py --level 260 --mutate edge` | `CHECKS/outputs/restricted_edge.normal.out` | `CHECKS/outputs/restricted_edge.optimized.out` |
| `.` | `CHECKS/restricted.py --level 260 --mutate zero` | `CHECKS/outputs/restricted_zero.normal.out` | `CHECKS/outputs/restricted_zero.optimized.out` |
| `.` | `CHECKS/transfer_coh.py --mutate degree` | `CHECKS/outputs/transfer_coh_degree.normal.out` | `CHECKS/outputs/transfer_coh_degree.optimized.out` |
| `.` | `CHECKS/transfer_coh.py --mutate galois` | `CHECKS/outputs/transfer_coh_galois.normal.out` | `CHECKS/outputs/transfer_coh_galois.optimized.out` |
| `.` | `CHECKS/transfer_four.py --mutate-degree` | `CHECKS/outputs/transfer_four_degree.normal.out` | `CHECKS/outputs/transfer_four_degree.optimized.out` |
| `.` | `CHECKS/support_rows.py --mutate root` | `CHECKS/outputs/support_rows_root.normal.out` | `CHECKS/outputs/support_rows_root.optimized.out` |
| `.` | `CHECKS/support_rows.py --mutate order` | `CHECKS/outputs/support_rows_order.normal.out` | `CHECKS/outputs/support_rows_order.optimized.out` |
| `.` | `CHECKS/strata.py --mutate root` | `CHECKS/outputs/strata_root.normal.out` | `CHECKS/outputs/strata_root.optimized.out` |
| `.` | `CHECKS/strata.py --mutate scalar` | `CHECKS/outputs/strata_scalar.normal.out` | `CHECKS/outputs/strata_scalar.optimized.out` |
| `.` | `CHECKS/resonance.py --mutate` | `CHECKS/outputs/resonance_bad.normal.out` | `CHECKS/outputs/resonance_bad.optimized.out` |
| `.` | `CHECKS/winding.py --plant-sign` | `CHECKS/outputs/winding.plant.normal.out` | `CHECKS/outputs/winding.plant.optimized.out` |
| `.` | `CHECKS/ternary.py --drop-face` | `CHECKS/outputs/ternary.plant.normal.out` | `CHECKS/outputs/ternary.plant.optimized.out` |
| `.` | `CHECKS/eta_character.py --mutate` | `CHECKS/outputs/eta_character_bad.normal.out` | `CHECKS/outputs/eta_character_bad.optimized.out` |
| `.` | `CHECKS/row_generators.py --mutate residue` | `CHECKS/outputs/row_generators_residue.normal.out` | `CHECKS/outputs/row_generators_residue.optimized.out` |
| `.` | `CHECKS/weyl_overlap.py --mutate census` | none | none |
| `.` | `CHECKS/weyl_overlap.py --mutate weyl` | none | none |
| `.` | `CHECKS/weyl_overlap.py --mutate frobenius` | none | none |
| `.` | `CHECKS/weyl_overlap.py --mutate degree` | none | none |
| `.` | `CHECKS/support.py --mutate rank` | none | none |
| `.` | `CHECKS/support.py --mutate frobenius` | none | none |
