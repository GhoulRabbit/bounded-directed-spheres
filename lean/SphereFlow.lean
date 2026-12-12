import SphereEntry
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {k : ℕ} {B C D : Set α} {x y : α}

open scoped Classical

theorem exchange {A : Set α} (ha : A.Finite) (p : Equiv.Perm α) :
    Nonempty (↥((p ⁻¹' A) \ A) ≃ ↥(A \ (p ⁻¹' A))) := by
  have hf := ha.preimage p.injective.injOn
  have he := ncard_preimage_of_injective_subset_range p.injective
    (show A ⊆ range p from fun y _ => p.surjective y)
  have eq : ((p ⁻¹' A) \ A).ncard = (A \ (p ⁻¹' A)).ncard := by
    have g := ncard_diff_add_ncard_of_subset (inter_subset_left : (p ⁻¹' A) ∩ A ⊆ _) hf
    have j := ncard_diff_add_ncard_of_subset (inter_subset_right : (p ⁻¹' A) ∩ A ⊆ _) ha
    have e : (p ⁻¹' A) \ ((p ⁻¹' A) ∩ A) = (p ⁻¹' A) \ A := by ext; simp
    have f : A \ ((p ⁻¹' A) ∩ A) = A \ (p ⁻¹' A) := by ext; simp
    rw [e,he] at g
    rw [f] at j
    omega
  letI := hf.diff (t:=A) |>.fintype
  letI := ha.diff (t:=p ⁻¹' A) |>.fintype
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simpa only [← Nat.card_eq_fintype_card, ← ncard_univ, ncard_coe] using eq

theorem One.into_iff (o : One S B C) (h : Bound S (2*d)) (q : Ticket α d) :
    q ∈ enters S B ↔ q.2.2 ∈ (S.perm q.1 q.2.1 ⁻¹' B) \ B := by
  constructor
  · rintro ⟨D,e,g,f⟩
    exact ⟨f,fun hb => disjoint_left.mp e.sep g hb⟩
  · rintro ⟨hg,hn⟩
    exact ⟨_,o.incoming h hn hg (at_edge S q.1 q.2.1 q.2.2),at_col _ _,hg⟩

theorem One.out_iff (o : One S B C) (h : Bound S (2*d)) (q : Ticket α d) :
    q ∈ event S B C ↔ q.2.2 ∈ B \ (S.perm q.1 q.2.1 ⁻¹' B) := by
  constructor
  · rintro ⟨hb,hc⟩
    exact ⟨hb,fun g => disjoint_left.mp o.sep g hc⟩
  · rintro ⟨hb,hc⟩
    exact ⟨hb,o.exit h hb (at_edge _ _ _ _) hc⟩

theorem balance (o : One S B C) (h : Bound S (2*d)) :
    (enters S B).ncard = (event S B C).ncard := by
  let f := fun t i => Classical.choice (exchange (o.left.cap h).1 (S.perm t i))
  let g : ∀ q ∈ enters S B, Ticket α d :=
    fun q hq => (q.1,q.2.1,(f q.1 q.2.1 ⟨q.2.2,(o.into_iff h q).mp hq⟩).val)
  apply ncard_congr g
  · intro q hq
    rw [o.out_iff h]
    exact (f q.1 q.2.1 ⟨q.2.2,(o.into_iff h q).mp hq⟩).property
  · rintro ⟨t,i,x⟩ ⟨u,j,y⟩ hx hy he
    simp only [g,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,e⟩ := he
    have a := (f t i).injective (Subtype.ext e)
    exact Prod.ext rfl (Prod.ext rfl (congrArg Subtype.val a))
  · rintro ⟨t,i,x⟩ hx
    let y := (f t i).symm ⟨x,(o.out_iff h _).mp hx⟩
    have hy : (t,i,y.val) ∈ enters S B := (o.into_iff h _).mpr y.property
    exact ⟨_,hy,Prod.ext rfl (Prod.ext rfl (congrArg Subtype.val ((f t i).apply_symm_apply _)))⟩

theorem event_sub (o : One S B C) : event S B C ⊆ enters S C :=
  fun _ hq => ⟨B,o,hq⟩

theorem traffic_pos (o : One S B C) (h : Bound S (2*d)) : 0 < (event S B C).ncard :=
  (ncard_pos ((incoming_cap h C).1.subset (event_sub o))).mpr (o.exists_event h)

end Sphere

#print axioms Sphere.exchange
#print axioms Sphere.One.into_iff
#print axioms Sphere.One.out_iff
#print axioms Sphere.balance
#print axioms Sphere.event_sub
#print axioms Sphere.traffic_pos
