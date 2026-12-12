import SphereCut
import SphereBudget
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {K : Set (Set α)} {B C D : Set α}

/-- A finite collection of columns, together with the budget for points that can leave it. -/
structure Patch (S : Steps α d) (K : Set (Set α)) : Prop where
  fin : K.Finite
  cols : ∀ B ∈ K, IsCol S B
  edge : Cap d (border S (⋃₀ K))

def front (S : Steps α d) (K : Set (Set α)) : Set (Set α) :=
  {D | D ∉ K ∧ ∃ B ∈ K, Link S B D}

theorem Patch.all_fin (p : Patch S K) (h : Bound S (2*d)) :
    (⋃₀ K).Finite := p.fin.sUnion fun B hb => ((p.cols B hb).cap h).1

theorem Patch.exterior (p : Patch S K) (c : IsCol S C) (hc : C ∉ K)
    {x : α} (hx : x ∈ C) : x ∉ ⋃₀ K := by
  rintro ⟨B,hB,hx'⟩
  have he := (c.eq hx).symm.trans ((p.cols B hB).eq hx')
  exact hc (he.symm ▸ hB)

theorem Patch.mark (p : Patch S K) (l : Link S B C) (hb : B ∈ K) (hc : C ∉ K) :
    share S B C ⊆ border S (⋃₀ K) := by
  obtain ⟨y,hy⟩ := l.right
  have hm : y ∈ C := hy ▸ at_col _ _
  rintro x ⟨hx,e⟩
  refine ⟨⟨B,hb,hx⟩,y,?_,p.exterior l.right hc hm⟩
  rw [e]
  exact Or.inr hm

theorem Patch.capture (p : Patch S K) (h : Bound S (2*d)) (l : Link S B C)
    (hb : B ∈ K) (hc : C ∉ K) : unitSet S B C ⊆ trapped S (⋃₀ K) := by
  rintro q ⟨o,hx,hy⟩
  let x := q.2.2
  let y := (arrival S q).2.2
  have move : Run S q.1 (q.1+1) x y := Run.one _ _ _
  constructor
  · intro a z g hz
    have nz : z ∉ C := fun h' => p.exterior l.right hc h' hz
    have e := o.incoming h nz hx g.mem
    have y' : y ∈ R S z := (g.join move).mem
    have hmem : y ∈ col S z := by
      rw [e.out h (at_col S z)] at y'
      exact y'.resolve_right fun r => disjoint_left.mp l.sep hy r
    have he := (col_eq hmem).symm.trans (l.left.eq hy)
    exact o.no_return h hx (he ▸ at_col S z) g.mem
  · intro b z g
    have e := (move.join g).mem
    have r : z ∉ C := fun hz => o.no_return h hz hy g.mem
    exact ⟨B,hb,o.exit h hx e r⟩

theorem front_parent {S : Steps α d} {K : Set (Set α)} :
    ∃ f : Set α → Set α, ∀ C ∈ front S K, f C ∈ K ∧ Link S (f C) C := by
  classical
  have g : ∀ C, ∃ B, C ∈ front S K → B ∈ K ∧ Link S B C := by
    intro C
    by_cases hc : C ∈ front S K
    · obtain ⟨B,hb,e⟩ := hc.2
      exact ⟨B,fun _ => ⟨hb,e⟩⟩
    · exact ⟨C,fun h => (hc h).elim⟩
  choose f hf using g
  exact ⟨f,hf⟩

theorem Patch.sum_cost (p : Patch S K) (f : Set α → Set α) (T : Finset (Set α))
    (g : ∀ C ∈ T, C ∉ K ∧ f C ∈ K ∧ Link S (f C) C) :
    (∑ C ∈ T, cost S (f C) C) ≤ d := by
  apply weight_le (f:=fun C => share S (f C) C) p.edge
  · exact fun C i => p.mark (g C i).2.2 (g C i).2.1 (g C i).1
  · intro C i D j hn
    have l := (g C i).2.2
    have r := (g D j).2.2
    by_cases e : f C = f D
    · rw [e] at l ⊢
      exact share_disjoint l r hn
    · exact Disjoint.mono (share_sub _ _ _) (share_sub _ _ _) (l.left.separate r.left e)

theorem Patch.size_step (p : Patch S K) (h : Bound S (2*d)) :
    Cap (d+d*d) (front S K) := by
  obtain ⟨f,hf⟩ := front_parent (S:=S) (K:=K)
  apply cap_check
  intro T ht
  have g : ∀ C ∈ T, C ∉ K ∧ f C ∈ K ∧ Link S (f C) C :=
    fun C i => ⟨(ht i).1,hf C (ht i)⟩
  have costs := p.sum_cost f T g
  have tolls : (∑ C ∈ T, toll S (f C) C) ≤ d*d := by
    apply weight_le (f:=fun C => unitSet S (f C) C) (cut_bound (p.all_fin h) p.edge)
    · exact fun C i => p.capture h (g C i).2.2 (g C i).2.1 (g C i).1
    · intro C i D j he
      apply disjoint_left.mpr
      rintro q ⟨_,a,_⟩ ⟨_,b,_⟩
      exact disjoint_left.mp ((g C i).2.2.right.separate (g D j).2.2.right he) a b
  calc
    _ = ∑ _C ∈ T, 1 := by simp
    _ ≤ ∑ C ∈ T, (cost S (f C) C + toll S (f C) C) :=
      Finset.sum_le_sum fun C i => cost_pos h (g C i).2.2
    _ ≤ _ := by rw [Finset.sum_add_distrib];exact Nat.add_le_add costs tolls

end Sphere

#print axioms Sphere.Patch.all_fin
#print axioms Sphere.Patch.exterior
#print axioms Sphere.Patch.mark
#print axioms Sphere.Patch.capture
#print axioms Sphere.front_parent
#print axioms Sphere.Patch.sum_cost
#print axioms Sphere.Patch.size_step
