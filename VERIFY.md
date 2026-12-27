# VERIFY.md — how to independently check this formalization

This project is **`sorry`-free** and **axiom-clean**: every headline theorem is proved from only
Lean/Mathlib's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `axiom`
declared anywhere. This file documents how to reproduce that verification from scratch.

- **Toolchain:** Lean `4.37.1`, Mathlib `v4.37.1` (pinned in `lean-toolchain`, `lakefile.toml`,
  `lake-manifest.json`). Install [`elan`](https://github.com/leanprover/elan); the pinned toolchain
  is fetched automatically.

## 1. Build

```sh
lake exe cache get   # download the prebuilt Mathlib cache (strongly recommended)
lake build           # compile the whole project; the Lean kernel checks every proof
```

A successful `lake build` already means the kernel accepted every proof term. `lake build` exits
non-zero on any error.

## 2. Axiom audit

`HadamardFc/Main.lean` restates each headline theorem (`#check`) and prints its axiom dependencies
(`#print axioms`). Run:

```sh
lake env lean HadamardFc/Main.lean
```

Every one of the ten headline theorems reports exactly `[propext, Classical.choice, Quot.sound]`:

```
'HadamardFc.BVPData.exists_unique_solClass'        depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.exists_unique_solution'        depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.lemma31_mpr_ac'                depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.lemma31_mp'                    depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.fixedPoint_boundary'           depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.ulamHyers_exists'              depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.ulamHyers'                     depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.generalizedUlamHyers'          depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.ulamHyersRassias'              depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardFc.BVPData.generalizedUlamHyersRassias'   depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx` appears, confirming there is no `sorry` behind any of them.

## 3. Independent kernel replay (leanchecker)

`leanchecker` ships with the Lean toolchain. It reads the compiled `.olean` files and re-checks the
proof terms directly against the kernel, independently of the elaborator that produced them — the
strongest, trust-minimizing confirmation that the declarations really do type-check. It re-verifies
the whole import closure (including the Mathlib declarations used), so it is slow.

```sh
lake env leanchecker HadamardFc
```

- Lean version: `4.37.1` (commit `6be762c`).
- Runtime (Apple arm64, Mathlib oleans already present): **~5 min 32 s** (`real 332.2 s`, `user 84.5 s`,
  `sys 315.9 s`).
- Result: **exit 0** — every declaration in the `HadamardFc` import closure was re-checked against
  the kernel with no errors. (`leanchecker` prints nothing on success and aborts with an error on the
  first declaration it cannot verify; a clean exit 0 therefore means all were accepted.)

(The `--fresh` mode additionally re-elaborates all of Mathlib from source and takes hours; it
re-validates Mathlib itself rather than this project, so it is not part of routine verification.)

## 4. Continuous integration

`.github/workflows/lean_action_ci.yml` runs, on every push and pull request:

1. `lake build` (via `leanprover/lean-action`, with the Mathlib cache);
2. the **axiom audit** of §2 — the job fails if any headline theorem regresses to a `sorry`
   (`sorryAx`) or acquires any axiom beyond the three standard ones, or if fewer than ten reports
   appear;
3. the **kernel replay** of §3 (`lake env leanchecker HadamardFc`).

See [`README.md`](README.md) for the paper→Lean map and [`PAPER_ISSUES.md`](PAPER_ISSUES.md) for the
issues found in the published proof and how they are resolved here.
