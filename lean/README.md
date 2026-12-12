# Exact-length spheres

[SphereMain.lean](SphereMain.lean) contains the two implications in Sphere.thresholds and the matching construction for two permutations in Sphere.two_colors. The starting object is a coloring by d permutations whose values are distinct at each point. Fwd and Bwd are bounds for all exact-length path endpoint sets in the given direction.

[SphereFrame.lean](SphereFrame.lean) puts finite walks in common time intervals. [SphereTails.lean](SphereTails.lean) and [SphereColumns.lean](SphereColumns.lean) prove the size and incidence statements. [SphereCut.lean](SphereCut.lean) counts one-way arrivals by simultaneous permutation trajectories. [SphereFront.lean](SphereFront.lean) and [SphereExpand.lean](SphereExpand.lean) propagate the finite-cut bound to balls. The undirected bound from the forward cap 2d is (2n+1)(1+n(d+d²))2d. For common cap k below 3d the bound used in [SphereLift.lean](SphereLift.lean) is (2n+1)2(n+1)k. The code also contains the weaker cubic argument obtained by local flow conservation.

[SphereStrip.lean](SphereStrip.lean), [SphereTheta.lean](SphereTheta.lean) and [SphereCode.lean](SphereCode.lean) verify the d = 2 integer-height construction. The arbitrary input permits fixed points and finite orbits. The output has no positive cycle, endpoint bounds five and six, and the exact orbit equivalence after projection.

The passage from unrestricted regular graphs to matching presentations, the sharp examples for d > 2, the topological compactification, and all Borel and measurable consequences use the mathematical arguments in the paper.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 169 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

