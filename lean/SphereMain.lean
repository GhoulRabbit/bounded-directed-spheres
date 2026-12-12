import SphereExpand
import SphereCode
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

/-! Main implications for permutation presentations, including the critical example
at two colors. The Borel and compact realizations are given in the accompanying paper. -/
theorem thresholds (A : Coloring α d) (x : α) (n : ℕ) :
    (Fwd A (2*d) → Cap ((2*n+1)*((1+n*(d+d*d))*(2*d))) (ball (undir A) x n)) ∧
    (∀ k, k < 3*d → Fwd A k → Bwd A k → Cap ((2*n+1)*(((n+1)*2)*k)) (ball (undir A) x n)) :=
  ⟨fun h => forward_quadratic h x n,fun _ hk h b => both_polynomial h b hk x n⟩

theorem two_colors (a b : Equiv.Perm α) :
    Fwd (examplePair a b) 5 ∧ Bwd (examplePair a b) 6 ∧
    (∀ n x, Path (arc (examplePair a b)) n x x → n = 0) ∧
    ∀ x y, Relation.EqvGen (arc (examplePair a b)) x y ↔ base a b x.1.1 y.1.1 :=
  ⟨(critical_spheres a b).1,(critical_spheres a b).2,fun _ _ h => no_cycle h,arbitrary_pair a b⟩

end Sphere

#print axioms Sphere.thresholds
#print axioms Sphere.two_colors
