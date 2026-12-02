# MMP-001A — Representation traps: fiber factorization

Date: 2026-12-02

Conceptual origin: A. Beth Jones / TGS:ATE (Representation Trap and ORION architecture).
Candidate formalization prepared for Matthew Chenoweth Wright / Monolithic LLC / EFMW.
No claim of coauthorship approval, ownership transfer, or physical validation is implied.

## Scope and source

Millennium Prize Packet for Matthew and Millie (2026-12-01), sections 3 and 10, especially the adoption of MMP-001 Proposition 1 and the revised Layer 6 valve definition. Universal 13-Layer Tri-Sphere Blueprint, December 1 entries on the frozen coupling and recognition. The current blueprint supersedes older gyroscopic-force and unitary-map representations where they conflict.

This package addresses MMP-001A, with a finite SD-001B preflight. It does not execute MAG-003 or FLUID-002, derive the physical valve law, establish the proposed tetrahedral geometry, or solve a Millennium Prize problem.

## Theorem and proof

Given functions p : X → Y and f : X → Z, define fiber constancy as:

    ∀ x x', p(x) = p(x') → f(x) = f(x').

There exists exactly one g : im(p) → Z with g(p(x)) = f(x) for every x if and only if fiber constancy holds.

Necessity follows by substitution. For sufficiency, choose a representative of each nonempty fiber and assign its f-value to that fiber. The constancy hypothesis ensures the assignment is independent of the representative. Every observed value has a preimage, so any two valid decoders agree there. Classical choice is used in the supplied implementation; the theorem does not claim that the decoder is computable, efficient, or available from finite training examples.

For the entire codomain Y, the exact additional condition is:

    Nonempty Z OR p is surjective.

A counterexample to the unqualified total-codomain statement is X = empty, Y = singleton, Z = empty. Both p and f exist, and fiber constancy is vacuous, but no total g : Y → Z exists. The image version covers this case correctly.

Corollaries in the Lean source:

- A single collision with different target values prohibits exact recovery from the rendering alone.
- A refinement of a sufficient rendering is sufficient for the same task.
- Exact recovery of the original state implies injectivity of the rendering.
- Deterministic coarse dynamics exist (given a default output) exactly when every pair of indistinguishable states has indistinguishable successors.

The last result is a prerequisite for a coarse-grained continuation law, not an Option C theorem about singularities.

## SD-001B preflight

Under an explicitly chosen interpretation of the packet, three independent four-way choices give C = Fin 4 × Fin 4 × Fin 4; an independent global breath mode gives A = C × Fin 3. Both directions of explicit bijections to Fin 64 and Fin 192 are stated in Lean. The separate global mode is an interpretation, not a derived canonical fact. If breath states belong to individual valves or constrain the choices, the state space must be revised before further modeling.

The projection A → C loses breath mode, and a fixed valve configuration paired with inhale and exhale provides a witness to the obstruction. The same projection is sufficient for recovering the valve configuration itself. This illustrates that sufficiency is task-dependent.

No geometric embedding, tetrahedral adjacency, temporal transition rule, energetic effect or physical standing law is supplied by these counts.

## Verification status

- Mathematical argument: supplied above.
- Lean 4.19.0 source: prepared, no deliberate proof holes. NOT RUN: Lean/Lake are absent in the current environment; external release download failed because GitHub could not be resolved. Compilation and dependency audit remain outstanding; syntax or tactic corrections may be needed.
- Python exhaustive check: PASS, 11,148 pairs of functions over small finite sets (domain sizes 0–4 and each codomain size 0–3). Tests unique image decoders and the exact total decoder condition. Three finite counterexamples to the unqualified total-codomain statement were found. Explicit encodings checked in both directions over all 64 and 192 states; 384 ordered pairs collide in the valve-only view while differing in breath mode. See finite-results.json.
- This finite check is not a proof assistant replay, independent review, complexity lower bound or physical experiment.

## Replay

With elan installed, from this directory:

    elan toolchain install leanprover/lean4:v4.19.0
    bash replay.sh

The `lean-toolchain` file pins the version. No Mathlib dependency is required. Inspect the recorded `#print axioms` output for every listed theorem; standard classical axioms are permitted for the choice-based argument, but `sorryAx` and unexpected axioms are not. A second reviewer should replay the source in a separate environment. The supplied replay script will not claim PASS if Lean exits unsuccessfully or if its log contains a proof-hole warning or `sorryAx`.

No repository changes or publications have been made by preparing this package.
