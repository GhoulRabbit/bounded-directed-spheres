import SphereFront
import SphereLift
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {K : Set (Set α)} {B C D : Set α}

open scoped Classical

theorem firstPatch (h : Bound S (2*d)) (x : α) : Patch S {col S x} := by
  refine ⟨finite_singleton _,?_,?_⟩
  · rintro _ rfl
    exact ⟨x,rfl⟩
  rw [sUnion_singleton]
  by_cases hne : (border S (col S x)).Nonempty
  · obtain ⟨y,hy,z,hz,hz'⟩ := hne
    have hd : 0 < d := by obtain ⟨i,_⟩ := S.idle 0 x; exact Nat.zero_lt_of_lt i.isLt
    have he : col S y ≠ col S z := fun e => hz' ((e.symm.trans (col_eq hy)) ▸ at_col S z)
    have l := (link_or_equal h (by omega) hz).resolve_left he
    have b := l.exact_size h
    rw [col_eq hy] at b
    exact cap_subset (A:=col S x) ⟨finite_cols h x,b.le⟩ (fun _ j => j.1)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp [Cap]

theorem new_cost (l : Link S B C) (h : Bound S (2*d)) :
    Cap (cost S B C) (C \ share S C B) := by
  have c : Cap d C := ⟨(l.right.cap h).1,(l.rev.exact_size h).le⟩
  have a := minus_bound c (share_sub S C B)
  have b := share_total h l
  unfold cost
  exact ⟨c.1.diff,by omega⟩

def enlarge (S : Steps α d) (K : Set (Set α)) := K ∪ front S K

theorem old_inside (h : Bound S (2*d)) (p : Patch S K) {x : α}
    (hx : x ∈ ⋃₀ K) : R S x ⊆ ⋃₀ enlarge S K := by
  obtain ⟨B,hb,hy⟩ := hx
  have hB := p.cols B hb
  have hd : 0 < d := by obtain ⟨i,_⟩ := S.idle 0 x; exact Nat.zero_lt_of_lt i.isLt
  intro z hz
  have g := link_or_equal h (by omega) hz
  rw [hB.eq hy] at g
  refine ⟨col S z,?_,at_col S z⟩
  by_cases he : col S z ∈ K
  · exact Or.inl he
  · exact Or.inr ⟨he,B,hb,g.resolve_left (fun e => he (e ▸ hb))⟩

theorem Patch.next (p : Patch S K) (h : Bound S (2*d)) : Patch S (enlarge S K) := by
  have nf := (p.size_step h).1
  obtain ⟨f,hf⟩ := front_parent (S:=S) (K:=K)
  refine ⟨p.fin.union nf,?_,?_⟩
  · rintro D (i|i)
    · exact p.cols D i
    · exact (hf D i).2.right
  let T := nf.toFinset
  have g : ∀ C ∈ T, C ∉ K ∧ f C ∈ K ∧ Link S (f C) C :=
    fun C i => ⟨(nf.mem_toFinset.mp i).1,hf C (nf.mem_toFinset.mp i)⟩
  have cap := cap_mono (cap_sum (T:=T) (w:=fun C => cost S (f C) C)
    (f:=fun C => C \ share S C (f C)) (fun C i => new_cost (g C i).2.2 h)) (p.sum_cost f T g)
  apply cap_subset cap
  rintro x ⟨⟨C,hC,hx⟩,y,hy,hn⟩
  rcases hC with c|c
  · exact (hn (old_inside h p ⟨C,c,hx⟩ hy)).elim
  · refine mem_biUnion (nf.mem_toFinset.mpr c) ⟨hx,?_⟩
    intro e
    have eq : R S x = C ∪ f C := e.2
    rw [eq] at hy
    exact hn (hy.elim (fun a => ⟨C,Or.inr c,a⟩) (fun a => ⟨f C,Or.inl (hf C c).1,a⟩))

def rounds (S : Steps α d) (K : Set (Set α)) : ℕ → Set (Set α)
  | 0 => K
  | n+1 => rounds S (enlarge S K) n

theorem rounds_cap (h : Bound S (2*d)) (p : Patch S K) (n : ℕ) :
    Cap (K.ncard + n*(d+d*d)) (rounds S K n) := by
  induction n generalizing K with
  | zero => rw [rounds,Nat.zero_mul,Nat.add_zero]; exact ⟨p.fin,le_rfl⟩
  | succ n ih =>
    rw [rounds]
    apply cap_mono (ih (p.next h))
    have j : (enlarge S K).ncard ≤ K.ncard + (d+d*d) :=
      (cap_add (A:=K) ⟨p.fin,le_refl K.ncard⟩ (p.size_step h)).2
    rw [Nat.succ_mul]
    omega

theorem expands_path {n j : ℕ} (r : Path (Link S) j B C) (hj : j ≤ n)
    (hb : B ∈ K) : C ∈ rounds S K n := by
  induction n generalizing K B j with
  | zero =>
    have he : j = 0 := by omega
    subst j
    cases r
    exact hb
  | succ n ih =>
    rw [rounds]
    cases r with
    | nil => exact ih (.nil _) (Nat.zero_le _) (Or.inl hb)
    | @step x y z m l rr =>
      apply ih rr (by omega)
      by_cases hy : y ∈ K
      · exact Or.inl hy
      · exact Or.inr ⟨hy,_,hb,l⟩

theorem sharp_column_growth (h : Bound S (2*d)) (x : α) (n : ℕ) :
    Cap (1+n*(d+d*d)) (ball (Link S) (col S x) n) := by
  have hg := rounds_cap h (firstPatch h x) n
  rw [ncard_singleton] at hg
  apply cap_subset hg
  rintro B ⟨m,hm,g⟩
  exact expands_path g hm (mem_singleton _)

theorem forward_quadratic {A : Coloring α d} (h : Fwd A (2*d)) (x : α) (n : ℕ) :
    Cap ((2*n+1)*((1+n*(d+d*d))*(2*d))) (ball (undir A) x n) := by
  have hd := Nat.zero_lt_of_lt A.first.isLt
  exact lift_ball (fwd_bound h) (by omega) x n (sharp_column_growth (fwd_bound h) x n)

end Sphere

#print axioms Sphere.firstPatch
#print axioms Sphere.new_cost
#print axioms Sphere.old_inside
#print axioms Sphere.Patch.next
#print axioms Sphere.rounds_cap
#print axioms Sphere.expands_path
#print axioms Sphere.sharp_column_growth
#print axioms Sphere.forward_quadratic
