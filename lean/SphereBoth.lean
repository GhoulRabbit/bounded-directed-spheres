import SphereColumns
import SphereRadius
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {k : ℕ} {B C D : Set α} {x y : α}

def joint (S : Steps α d) (B C : Set α) : Set α := {x | R S x = B ∪ C}

theorem joint_size (h : Bound S k) (l : Link S B C) : d ≤ (joint S B C).ncard := by
  obtain ⟨x,hx⟩ := l.full
  have e : joint S B C = row S x := by unfold joint row;rw [hx]
  rw [e]
  exact row_size h x

theorem at_most_two (h : Bound S k) (hk : k < 3*d) (r : Back S k)
    (T : Finset (Set α)) (g : ∀ C ∈ T, Link S B C) : T.card ≤ 2 := by
  by_cases hh : T.Nonempty
  · obtain ⟨C,hC⟩ := hh
    obtain ⟨x,hx⟩ := (g C hC).left
    have hx' : x ∈ B := hx ▸ at_col _ _
    have lo : T.card*d ≤ ∑ D ∈ T, (joint S B D).ncard := by
      simpa using (Finset.sum_le_sum (s:=T) (f:=fun _ => d)
        (g:=fun D => (joint S B D).ncard) (fun D hD => joint_size h (g D hD)))
    have hi : (∑ D ∈ T, (joint S B D).ncard) ≤ k := by
      apply weight_le (r x)
      · intro D _ z hz
        change x ∈ R S z
        rw [show R S z = B ∪ D from hz]
        exact Or.inl hx'
      · intro D i A j hn
        apply disjoint_left.mpr
        intro z hz hw
        have hD : R S z = B ∪ D := hz
        have hA : R S z = B ∪ A := hw
        exact hn (distinct_joint (g D i) (g A j) (hD.symm.trans hA))
    by_contra! hlt
    exact (not_le.mpr hk) ((Nat.mul_le_mul_right d hlt).trans (lo.trans hi))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh];simp

theorem two_law (h : Bound S k) (hk : k < 3*d) (r : Back S k) :
    Law (Link S) (fun _ _ => 1) (fun _ _ => 0) 2 0 := by
  classical
  constructor
  · intro B
    refine ⟨by decide,fun T g => ?_⟩
    simpa using at_most_two h hk r T (fun _ i => (g _ i).2)
  · intro B C l
    refine ⟨by decide,fun T g => ?_⟩
    have hn : B ∉ T := fun i => (g _ i).1 rfl
    have hh : ∀ D ∈ insert B T, Link S C D := by
      intro D hD
      rcases Finset.mem_insert.mp hD with rfl|i
      · exact l.rev
      · exact (g D i).2
    have s := at_most_two h hk r _ hh
    rw [Finset.card_insert_of_not_mem hn] at s
    simpa using (show T.card ≤ 1 by omega)

theorem two_ball (h : Bound S k) (hk : k < 3*d) (r : Back S k)
    (B : Set α) (n : ℕ) : Cap ((n+1)*2) (ball (Link S) B n) := by
  simpa using ball_bound (two_law h hk r) B n

end Sphere

#print axioms Sphere.joint_size
#print axioms Sphere.at_most_two
#print axioms Sphere.two_law
#print axioms Sphere.two_ball
