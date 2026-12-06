# Main theorems of version 1.0 in Lean 4

This folder formalizes Theorems A, B, B′ and C of version 1.0 of the paper; `../README.md` lists the Lean names. It also contains its own copy of the unbounded denominators theorem of Calegari, Dimitrov and Tang.

Formalization: Jingjing Wei's team.

## Checking

The toolchain is Lean v4.33.1. The dependency, a public Lean formalization of Fermat's Last Theorem, is pinned by commit in `lakefile.toml`, and `lake-manifest.json` records the exact revisions of all dependencies, including Mathlib. No Mathlib cache exists for that revision, so Mathlib is built from source. The environment variable below stops Mathlib's update hook from trying to download a cache. With elan installed, run:

```
MATHLIB_NO_CACHE_ON_UPDATE=1 lake build +OggCES.PaperVerification
```

`OggCES/PaperVerification.lean` names 33 declarations. Among them are:
- the four main theorems;
- both forms of the unbounded denominators theorem;
- the Mordell–Weil corollary at the elliptic points;
- the groups at levels 25, 49 and 121 of the appendix.

The build fails if any of these 33 declarations depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A fresh build runs 16,131 jobs and finishes without errors.

## License

This folder is licensed under the Apache License 2.0; see `LICENSE`. `NOTICE` reproduces the notice of the Fermat's Last Theorem formalization, from which some of the files are adapted.
