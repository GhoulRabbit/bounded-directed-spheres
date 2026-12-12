import SphereFrame
import SphereBoth
import SphereBudget
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

variable {A : Coloring α d} {k : ℕ} {x y z : α} {t : ℤ} {n : ℕ}

theorem lower_clock (h : Bound (moving A) k) (hk : k < 3*d)
    (step : arc A (frame A t x) (frame A (t+1) y)) :
    col (moving A) x = col (moving A) y ∨ Link (moving A) (col (moving A) x) (col (moving A) y) := by
  obtain ⟨i,hi⟩ := step
  rw [← moving_step] at hi
  rw [← (frame A (t+1)).injective hi]
  exact link_or_equal h hk (at_edge _ _ _ _)

theorem lower_move (h : Bound (moving A) k) (hk : k < 3*d)
    (step : undir A (frame A t x) z) :
    ∃ u w, t-1 ≤ u ∧ u ≤ t+1 ∧ frame A u w = z ∧
    (col (moving A) x = col (moving A) w ∨ Link (moving A) (col (moving A) x) (col (moving A) w)) := by
  rcases step with a | a
  · refine ⟨t+1,(frame A (t+1)).symm z,by omega,le_rfl,Equiv.apply_symm_apply _ _,?_⟩
    exact lower_clock h hk (by rwa [Equiv.apply_symm_apply])
  · let w := (frame A (t-1)).symm z
    have p : arc A (frame A (t-1) w) (frame A (t-1+1) x) := by
      simp only [w,Equiv.apply_symm_apply,sub_add_cancel]
      exact a
    refine ⟨t-1,w,le_rfl,by omega,Equiv.apply_symm_apply _ _,?_⟩
    exact (lower_clock h hk p).imp Eq.symm Link.rev

theorem lift_path (h : Bound (moving A) k) (hk : k < 3*d)
    (r : Path (undir A) n (frame A t x) z) :
    ∃ u w, t-n ≤ u ∧ u ≤ t+n ∧ frame A u w = z ∧
      col (moving A) w ∈ ball (Link (moving A)) (col (moving A) x) n := by
  induction n generalizing x t with
  | zero =>
    cases r
    exact ⟨t,x,by omega,by omega,rfl,0,le_rfl,.nil _⟩
  | succ n ih =>
    cases r with
    | step e f =>
      obtain ⟨u,w,hu,hw,rfl,hc⟩ := lower_move h hk e
      obtain ⟨v,y,hv,hv',he,m,hm,g⟩ := ih f
      refine ⟨v,y,by omega,by omega,he,?_⟩
      rcases hc with hc | hc
      · rw [hc]
        exact ⟨m,by omega,g⟩
      · exact ⟨m+1,Nat.succ_le_succ hm,.step hc g⟩

theorem inside_cols {S : Steps α d} (c : IsCol S (col S x)) {B : Set α}
    (hr : B ∈ ball (Link S) (col S x) n) : IsCol S B := by
  obtain ⟨m,_,p⟩ := hr
  suffices ∀ {C D : Set α} {j : ℕ}, Path (Link S) j C D → IsCol S C → IsCol S D from
    this p c
  intro C D j f
  induction f with
  | nil => exact fun h => h
  | step e _ ih => exact fun _ => ih e.right

theorem lift_ball (h : Bound (moving A) k) (hk : k < 3*d) (x : α) (n : ℕ)
    {q : ℕ} (hq : Cap q (ball (Link (moving A)) (col (moving A) x) n)) :
    Cap ((2*n+1)*(q*k)) (ball (undir A) x n) := by
  let T := ball (Link (moving A)) (col (moving A) x) n
  have ht : Cap (q*k) (⋃ C ∈ T, C) := cap_bi (f:=id) hq
    (fun _ hc => (inside_cols ⟨x,rfl⟩ hc).cap h)
  let F := Finset.Icc (-(n:ℤ)) n
  have hf : Cap (2*n+1) (F : Set ℤ) := by
    apply cap_mono (cap_finset F)
    rw [show F = Finset.Icc (-(n:ℤ)) n from rfl,Int.card_Icc]
    omega
  apply cap_subset (cap_bi (f:=fun j => frame A j '' (⋃ C ∈ T, C)) hf
    (fun j _ => cap_image ht (frame A j)))
  rintro z ⟨r,hr,p⟩
  rw [← frame_zero A x] at p
  obtain ⟨u,w,h₁,h₂,e,m,hm,g⟩ := lift_path h hk p
  have hu : u ∈ (F : Set ℤ) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hw : col (moving A) w ∈ T := ⟨m,hm.trans hr,g⟩
  exact mem_biUnion hu ⟨w,mem_biUnion hw (at_col _ _),e⟩

theorem forward_polynomial (h : Fwd A (2*d)) (x : α) (n : ℕ) :
    Cap ((2*n+1)*(((n+1)*(d*(n*M d+1)))*(2*d))) (ball (undir A) x n) := by
  have hd := Nat.zero_lt_of_lt A.first.isLt
  exact lift_ball (fwd_bound h) (by omega) x n (one_ball (fwd_bound h) hd _ _)

theorem both_polynomial (h : Fwd A k) (b : Bwd A k) (hk : k < 3*d) (x : α) (n : ℕ) :
    Cap ((2*n+1)*(((n+1)*2)*k)) (ball (undir A) x n) :=
  lift_ball (fwd_bound h) hk x n (two_ball (fwd_bound h) hk (bwd_bound b) _ _)

end Sphere

#print axioms Sphere.lower_clock
#print axioms Sphere.lower_move
#print axioms Sphere.lift_path
#print axioms Sphere.inside_cols
#print axioms Sphere.lift_ball
#print axioms Sphere.forward_polynomial
#print axioms Sphere.both_polynomial
