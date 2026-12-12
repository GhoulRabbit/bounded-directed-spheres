import SphereTails
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {k : ℕ} {B C D : Set α} {x y : α}

def IsCol (S : Steps α d) (B : Set α) : Prop := ∃ x, col S x = B

theorem IsCol.eq (g : IsCol S B) (hx : x ∈ B) : col S x = B := by
  obtain ⟨z,rfl⟩ := g
  exact col_eq hx

theorem IsCol.cap (g : IsCol S B) (h : Bound S k) : Cap k B := by
  obtain ⟨z,rfl⟩ := g
  exact cap_subset (h z) (at_col_sub S z)

theorem IsCol.size (g : IsCol S B) (h : Bound S k) : d ≤ B.ncard := by
  obtain ⟨z,rfl⟩ := g
  exact col_size h z

theorem IsCol.separate (g : IsCol S B) (g' : IsCol S C) (hne : B ≠ C) :
    Disjoint B C := disjoint_left.mpr fun _ hy hz => hne ((g.eq hy).symm.trans (g'.eq hz))

theorem IsCol.sub (g : IsCol S C) (hy : y ∈ C) (hr : y ∈ R S x) : C ⊆ R S x :=
  g.eq hy ▸ col_inside hr

theorem IsCol.self (g : IsCol S C) (hy : y ∈ C) : C ⊆ R S y :=
  g.sub hy (here S y)

structure Link (S : Steps α d) (B C : Set α) : Prop where
  left : IsCol S B
  right : IsCol S C
  ne : B ≠ C
  full : ∃ z, R S z = B ∪ C

theorem Link.rev (l : Link S B C) : Link S C B :=
  ⟨l.right,l.left,l.ne.symm,by rw [union_comm];exact l.full⟩

theorem Link.sep (l : Link S B C) : Disjoint B C :=
  l.left.separate l.right l.ne

theorem Link.total (l : Link S B C) (h : Bound S k) : B.ncard + C.ncard ≤ k := by
  obtain ⟨z,hz⟩ := l.full
  have f := h z
  rw [← ncard_union_eq l.sep (l.left.cap h).1 (l.right.cap h).1,← hz]
  exact f.2

theorem Link.exact_size (l : Link S B C) (h : Bound S (2*d)) : B.ncard = d := by
  have := l.total h
  have := l.right.size h
  have := l.left.size h
  omega

theorem narrow_cover (h : Bound S k) (hk : k < 3*d)
    (b : IsCol S B) (c : IsCol S C) (hne : B ≠ C)
    (hb : B ⊆ R S x) (hc : C ⊆ R S x) : R S x = B ∪ C := by
  apply Subset.antisymm _ (union_subset hb hc)
  intro y hy
  by_contra he
  have f := (h x).1
  have f₁ := f.subset hb
  have f₂ := f.subset hc
  have f₃ := finite_cols h y
  have hD : Disjoint (B ∪ C) (col S y) := by
    rw [disjoint_union_left]
    constructor
    · apply b.separate ⟨y,rfl⟩
      exact fun e => he (Or.inl (e.symm ▸ at_col S y))
    · apply c.separate ⟨y,rfl⟩
      exact fun e => he (Or.inr (e.symm ▸ at_col S y))
  have g := (ncard_le_ncard (union_subset (union_subset hb hc) (col_inside hy)) f).trans (h x).2
  rw [ncard_union_eq hD (f₁.union f₂) f₃,ncard_union_eq (b.separate c hne) f₁ f₂] at g
  have := b.size h
  have := c.size h
  have := col_size h y
  omega

theorem link_or_equal (h : Bound S k) (hk : k < 3*d)
    (r : y ∈ R S x) : col S x = col S y ∨ Link S (col S x) (col S y) := by
  by_cases e : col S x = col S y
  · exact Or.inl e
  let b : IsCol S (col S x) := ⟨x,rfl⟩
  let c : IsCol S (col S y) := ⟨y,rfl⟩
  exact Or.inr ⟨b,c,e,x,narrow_cover h hk b c e (at_col_sub S x) (col_inside r)⟩

def share (S : Steps α d) (B C : Set α) : Set α :=
  {x ∈ B | R S x = B ∪ C}

theorem share_sub (S : Steps α d) (B C : Set α) : share S B C ⊆ B := fun _ hx => hx.1

theorem distinct_joint (l : Link S B C) (r : Link S B D)
    (e : B ∪ C = B ∪ D) : C = D := by
  obtain ⟨x,hx⟩ := l.right
  have hx' : x ∈ C := hx ▸ at_col S x
  have he : x ∈ B ∪ D := e ▸ (show x ∈ B ∪ C from Or.inr hx')
  have hx'' := he.resolve_left fun g => disjoint_left.mp l.sep g hx'
  exact (hx.symm.trans (r.right.eq hx''))

theorem share_disjoint (l : Link S B C) (r : Link S B D) (hne : C ≠ D) :
    Disjoint (share S B C) (share S B D) :=
  disjoint_left.mpr fun _ a b => hne (distinct_joint l r (a.2.symm.trans b.2))

theorem share_total (h : Bound S k) (l : Link S B C) :
    d ≤ (share S B C).ncard + (share S C B).ncard := by
  obtain ⟨z,hz⟩ := l.full
  have hs : row S z ⊆ share S B C ∪ share S C B := by
    intro a ha
    have e := (show R S a = R S z from ha).trans hz
    have i := here S a
    rw [e] at i
    exact i.elim (fun hi => Or.inl ⟨hi,e⟩) fun hi => Or.inr ⟨hi,e.trans (union_comm B C)⟩
  have f := ((l.left.cap h).1.subset (share_sub S B C)).union
    ((l.right.cap h).1.subset (share_sub S C B))
  exact (row_size h z).trans ((ncard_le_ncard hs f).trans (ncard_union_le _ _))

end Sphere

#print axioms Sphere.IsCol.eq
#print axioms Sphere.IsCol.cap
#print axioms Sphere.IsCol.size
#print axioms Sphere.IsCol.separate
#print axioms Sphere.IsCol.sub
#print axioms Sphere.IsCol.self
#print axioms Sphere.Link.rev
#print axioms Sphere.Link.sep
#print axioms Sphere.Link.total
#print axioms Sphere.Link.exact_size
#print axioms Sphere.narrow_cover
#print axioms Sphere.link_or_equal
#print axioms Sphere.share_sub
#print axioms Sphere.distinct_joint
#print axioms Sphere.share_disjoint
#print axioms Sphere.share_total
