import SphereWalk
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

open scoped Classical
variable {β : Type*} {k m : ℕ} {A B : Set α}

theorem cap_mono (h : Cap k A) (h' : k ≤ m) : Cap m A := ⟨h.1,h.2.trans h'⟩
theorem cap_add (ha : Cap k A) (hb : Cap m B) : Cap (k+m) (A ∪ B) :=
  ⟨ha.1.union hb.1,(ncard_union_le _ _).trans (Nat.add_le_add ha.2 hb.2)⟩

theorem cap_image (h : Cap k A) (f : α → β) : Cap k (f '' A) :=
  ⟨h.1.image f,(ncard_image_le h.1).trans h.2⟩

theorem cap_check (h : ∀ T : Finset α, (T : Set α) ⊆ A → T.card ≤ k) : Cap k A := by
  have hf : A.Finite := by
    by_contra g
    obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq g (k+1)
    exact (Nat.not_succ_le_self k) (hc.ge.trans (h T hT))
  refine ⟨hf,?_⟩
  rw [ncard_eq_toFinset_card _ hf]
  exact h _ (by simp)

theorem cap_single (x : α) : Cap 1 ({x} : Set α) :=
  ⟨finite_singleton _, by simp⟩

theorem cap_finset (s : Finset α) : Cap s.card (s : Set α) :=
  ⟨s.finite_toSet,by simp⟩

theorem cap_sum {T : Finset β} {f : β → Set α} {w : β → ℕ}
    (h : ∀ i ∈ T, Cap (w i) (f i)) :
    Cap (∑ i ∈ T, w i) (⋃ i ∈ T, f i) := by
  induction T using Finset.induction_on with
  | empty => simp [Cap]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact cap_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem cap_bi {T : Set β} {f : β → Set α} (h : Cap k T)
    (g : ∀ i ∈ T, Cap m (f i)) : Cap (k*m) (⋃ i ∈ T, f i) := by
  have h' := cap_sum (T:=h.1.toFinset) (w:=fun _ => m) (f:=f)
    (fun i hi => g i (h.1.mem_toFinset.mp hi))
  simp only [Finset.sum_const,smul_eq_mul,Set.Finite.mem_toFinset] at h'
  apply cap_mono h'
  exact Nat.mul_le_mul_right m (by rw [← ncard_eq_toFinset_card _ h.1];exact h.2)

theorem weight_le {T : Finset β} {f : β → Set α} (h : Cap k A)
    (g : ∀ i ∈ T, f i ⊆ A)
    (dis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (f i) (f j)) :
    (∑ i ∈ T, (f i).ncard) ≤ k := by
  suffices hh : (⋃ i ∈ T, f i).ncard = ∑ i ∈ T, (f i).ncard by
    rw [← hh]
    apply (cap_subset h ?_).2
    exact iUnion₂_subset g
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    have g' : ∀ j ∈ T, f j ⊆ A := fun j hj => g _ (Finset.mem_insert_of_mem hj)
    have hdis : Disjoint (f i) (⋃ j ∈ T, f j) := by
      rw [disjoint_iUnion_right]
      intro j
      rw [disjoint_iUnion_right]
      intro hj
      exact dis _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hj)
        (by rintro rfl; exact hi hj)
    rw [ncard_union_eq hdis (h.1.subset (g _ (Finset.mem_insert_self _ _)))
      (h.1.subset (iUnion₂_subset g')),ih g' (fun a ha b hb =>
        dis a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))]

theorem minus_bound (ha : Cap k A) (hs : B ⊆ A) :
    (A \ B).ncard + B.ncard ≤ k := by
  have he : (A \ B) ∪ B = A := diff_union_of_subset hs
  rw [← ncard_union_eq disjoint_sdiff_left (ha.1.diff) (ha.1.subset hs), he]
  exact ha.2

theorem cap_prod {T : Set β} (h : Cap k A) (ht : Cap m T) :
    Cap (k*m) (A ×ˢ T) := by
  apply cap_subset (cap_bi (f:=fun x => (fun t => (x,t)) '' T) h
    (fun x _ => cap_image ht (fun t => (x,t))))
  exact fun p hp => mem_biUnion hp.1 ⟨p.2,hp.2,rfl⟩

theorem cap_fin (d : ℕ) : Cap d (Set.univ : Set (Fin d)) :=
  ⟨finite_univ,by simp [Set.ncard_univ,Nat.card_eq_fintype_card]⟩

end Sphere

#print axioms Sphere.cap_mono
#print axioms Sphere.cap_add
#print axioms Sphere.cap_image
#print axioms Sphere.cap_check
#print axioms Sphere.cap_single
#print axioms Sphere.cap_finset
#print axioms Sphere.cap_sum
#print axioms Sphere.cap_bi
#print axioms Sphere.weight_le
#print axioms Sphere.minus_bound
#print axioms Sphere.cap_prod
#print axioms Sphere.cap_fin
