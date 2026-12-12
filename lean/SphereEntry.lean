import SphereOneWay
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {k : ℕ} {B C D : Set α} {x y : α}

abbrev Ticket (α : Type*) (d : ℕ) := ℤ × Fin d × α

def enters (S : Steps α d) (C : Set α) : Set (Ticket α d) :=
  {q | ∃ B, One S B C ∧ q ∈ event S B C}

def arrival (S : Steps α d) (q : Ticket α d) : Ticket α d :=
  (q.1,q.2.1,S.perm q.1 q.2.1 q.2.2)

theorem arrival_inj (S : Steps α d) : Function.Injective (arrival S) := by
  rintro ⟨j,i,x⟩ ⟨t,k,y⟩ h
  simp only [arrival,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,e⟩ := h
  rw [(S.perm _ _).injective e]

theorem One.even_next (o : One S B C) (h : Bound S (2*d)) {j : ℤ}
    {i : Fin d} (hx : x ∈ B) (hy : S.perm j i x ∈ C) :
    (fun u => S.perm (j+1) u (S.perm j i x)) '' univ = C := by
  apply eq_of_subset_of_ncard_le _ _ (o.right.cap h).1
  · rintro _ ⟨u,_,rfl⟩
    apply o.exit h hx ((Run.one j i x).join (Run.one (j+1) u _)).mem
    exact fun hb => o.no_return h hb hy (at_edge _ _ _ _)
  · rw [ncard_image_of_injective _ (S.distinct _ _),ncard_univ,Nat.card_eq_fintype_card,
      Fintype.card_fin,o.rev.exact_size h]

theorem One.seal (o : One S B C) (h : Bound S (2*d))
    {j t : ℤ} {i : Fin d} (hx : x ∈ B) (hy : S.perm j i x ∈ C)
    (ht : j+2 ≤ t) (u : Fin d) : MapsTo (S.perm t u) C C := by
  intro z hz
  obtain ⟨v,_,rfl⟩ := (show z ∈ (fun v => S.perm (j+1) v (S.perm j i x)) '' univ by
    rwa [o.even_next h hx hy])
  have step := (((Run.one (S:=S) j i x).join (Run.one (j+1) v _)).join
    (.still (show j+1+1 ≤ t by omega))).join (Run.one t u _)
  apply o.exit h hx step.mem
  exact fun hb => o.no_return h hb hz (at_edge _ _ _ _)

theorem short_span (h : Bound S (2*d)) {p q : Ticket α d}
    (hp : p ∈ enters S C) (hq : q ∈ enters S C) : q.1 ≤ p.1+1 := by
  obtain ⟨B,o,hx,hy⟩ := hp
  obtain ⟨D,e,ha,hb⟩ := hq
  by_contra! bad
  have hc := o.seal h hx hy (show p.1+2 ≤ q.1 by omega) q.2.1
  exact disjoint_left.mp e.sep ha (hitBack (o.right.cap h).1 _ hc hb)

theorem span_pair {α : Type*} (g : α → ℤ) {T : Set α}
    (h : ∀ p ∈ T, ∀ q ∈ T, g q ≤ g p + 1) :
    ∃ j : ℤ, ∀ p ∈ T, g p = j ∨ g p = j + 1 := by
  by_cases ht : T.Nonempty
  · obtain ⟨p,hp⟩ := ht
    by_cases hu : ∃ u ∈ T, g u < g p
    · obtain ⟨u,hu,hs⟩ := hu
      refine ⟨g u,fun q hq => ?_⟩
      have := h u hu q hq
      have := h q hq p hp
      omega
    · push_neg at hu
      refine ⟨g p,fun q hq => ?_⟩
      have := h p hp q hq
      have := hu q hq
      omega
  · exact ⟨0,fun p hp => (ht ⟨p,hp⟩).elim⟩

def M (d : ℕ) := 2*(d*d)

theorem incoming_cap (h : Bound S (2*d)) (C : Set α) :
    Cap (M d) (enters S C) := by
  by_cases he : (enters S C).Nonempty
  · obtain ⟨p,B,o,_⟩ := he
    obtain ⟨j,hj⟩ := span_pair Prod.fst (fun _ a _ b => short_span h a b : ∀ p ∈ enters S C,
      ∀ q ∈ enters S C, q.1 ≤ p.1+1)
    have hc : Cap d C := ⟨(o.right.cap h).1,(o.rev.exact_size h).le⟩
    have hh := cap_prod (cap_add (cap_single j) (cap_single (j+1))) (cap_prod (cap_fin d) hc)
    have sub : arrival S '' enters S C ⊆ ({j} ∪ {j+1} : Set ℤ) ×ˢ (univ : Set (Fin d)) ×ˢ C := by
      rintro _ ⟨q,hq,rfl⟩
      have a := hj q hq
      obtain ⟨D,_,_,g⟩ := hq
      exact ⟨a,mem_univ _,g⟩
    have g := cap_subset hh sub
    refine ⟨Set.Finite.of_finite_image g.1 (arrival_inj S).injOn,?_⟩
    have hh' := g.2
    rwa [ncard_image_of_injective _ (arrival_inj S)] at hh'
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    simp [Cap]

end Sphere

#print axioms Sphere.arrival_inj
#print axioms Sphere.One.even_next
#print axioms Sphere.One.seal
#print axioms Sphere.short_span
#print axioms Sphere.span_pair
#print axioms Sphere.incoming_cap
