import SphereFlow
import SphereRadius
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {k : ℕ} {B C D : Set α} {x y : α}

noncomputable def cost (S : Steps α d) (B C : Set α) := (share S B C).ncard

def unitSet (S : Steps α d) (B C : Set α) : Set (Ticket α d) :=
  {q | One S C B ∧ q ∈ event S C B}

noncomputable def toll (S : Steps α d) (B C : Set α) := (unitSet S B C).ncard

theorem toll_eq (o : One S C B) : toll S B C = (event S C B).ncard := by
  unfold toll
  congr 1
  ext q
  simp [unitSet,o]

theorem cost_zero (h : Bound S (2*d)) (l : Link S B C) (hp : cost S B C = 0) : One S C B :=
  ⟨l.rev,(ncard_eq_zero ((l.left.cap h).1.subset (share_sub S B C))).mp hp⟩

theorem cost_pos (h : Bound S (2*d)) (l : Link S B C) : 1 ≤ cost S B C + toll S B C := by
  by_cases hz : cost S B C = 0
  · have o := cost_zero h l hz
    rw [hz,zero_add,toll_eq o]
    exact traffic_pos o h
  · omega

theorem toll_le (h : Bound S (2*d)) (B : Set α) (T : Finset (Set α)) :
    (∑ D ∈ T, toll S B D) ≤ (enters S B).ncard := by
  apply weight_le (f:=unitSet S B) (A:=enters S B) ⟨(incoming_cap h B).1,le_rfl⟩
  · exact fun D _ _ hx => ⟨D,hx⟩
  · intro D _ A _ he
    apply disjoint_left.mpr
    rintro q ⟨o,hq⟩ ⟨g,hh⟩
    exact disjoint_left.mp (o.left.separate g.left he) hq.1 hh.1

theorem root_cost (h : Bound S (2*d)) (B : Set α) {T : Finset (Set α)}
    (hg : ∀ D ∈ T, Link S B D) : (∑ D ∈ T, cost S B D) ≤ d := by
  by_cases hh : T.Nonempty
  · obtain ⟨D,hD⟩ := hh
    have l := hg D hD
    have c : Cap d B := ⟨(l.left.cap h).1,(l.exact_size h).le⟩
    exact weight_le (f:=share S B) c (fun E _ => share_sub _ _ _)
      (fun _ i _ j => share_disjoint (hg _ i) (hg _ j))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh]
    simp

theorem after_cost (h : Bound S (2*d)) (l : Link S B C) {T : Finset (Set α)}
    (hg : ∀ D ∈ T, D ≠ B ∧ Link S C D) : (∑ D ∈ T, cost S C D) ≤ cost S B C := by
  have c : Cap d C := ⟨(l.right.cap h).1,(l.rev.exact_size h).le⟩
  have a := minus_bound c (share_sub S C B)
  have b := share_total h l
  have hh : Cap (cost S B C) (C \ share S C B) := by
    unfold cost
    exact ⟨c.1.diff,by omega⟩
  apply weight_le (f:=share S C) hh
  · intro D hD x hx
    have g := hg D hD
    exact ⟨hx.1, fun he => disjoint_left.mp (share_disjoint g.2 l.rev g.1) hx he⟩
  · exact fun _ i _ j => share_disjoint (hg _ i).2 (hg _ j).2

theorem after_toll (h : Bound S (2*d)) (l : Link S B C) (T : Finset (Set α)) :
    (∑ D ∈ T, toll S C D) ≤ cost S B C * M d + toll S B C := by
  apply (toll_le h C T).trans
  by_cases hz : cost S B C = 0
  · have o := cost_zero h l hz
    rw [hz,zero_mul,zero_add,toll_eq o,balance o h]
  · have hl := Nat.mul_le_mul_right (M d) (show 1 ≤ cost S B C by omega)
    rw [one_mul] at hl
    exact (incoming_cap h C).2.trans (hl.trans (Nat.le_add_right _ _))

theorem one_law (h : Bound S (2*d)) (hd : 1 ≤ d) :
    Law (Link S) (cost S) (toll S) d (M d) := by
  constructor
  · intro B
    refine ⟨by omega,fun T g => ⟨root_cost h B (fun _ i => (g _ i).2),?_⟩⟩
    rw [Nat.add_zero]
    have hl := Nat.mul_le_mul_right (M d) hd
    rw [one_mul] at hl
    exact (toll_le h B T).trans ((incoming_cap h B).2.trans hl)
  · exact fun _ _ l => ⟨cost_pos h l,fun T g => ⟨after_cost h l g,after_toll h l T⟩⟩

theorem one_ball (h : Bound S (2*d)) (hd : 1 ≤ d) (B : Set α) (n : ℕ) :
    Cap ((n+1)*(d*(n*M d+1))) (ball (Link S) B n) :=
  ball_bound (one_law h hd) B n

end Sphere

#print axioms Sphere.toll_eq
#print axioms Sphere.cost_zero
#print axioms Sphere.cost_pos
#print axioms Sphere.toll_le
#print axioms Sphere.root_cost
#print axioms Sphere.after_cost
#print axioms Sphere.after_toll
#print axioms Sphere.one_law
#print axioms Sphere.one_ball
