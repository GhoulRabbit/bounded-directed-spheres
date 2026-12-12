import SphereWalk
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

variable {S : Steps α d} {k : ℕ}

theorem hitBack {A : Set α} (ha : A.Finite) (f : Equiv.Perm α) (hm : MapsTo f A A)
    {x : α} (hx : f x ∈ A) : x ∈ A := by
  have he : f '' A = A := eq_of_subset_of_ncard_le hm.image_subset
    (ncard_image_of_injective A f.injective).ge ha
  obtain ⟨z,hz,h⟩ := (show f x ∈ f '' A by rwa [he])
  exact f.injective h ▸ hz

theorem constant_perm {A : Set α} (ha : A.Finite) (f : Equiv.Perm α) (hm : MapsTo f A A)
    (g : α → Set α) (h : ∀ y ∈ A, g (f y) ⊆ g y) {x : α} (hx : x ∈ A) :
    g (f x) = g x := by
  let B := {z ∈ A | g z ⊆ g (f x)}
  have hb : B.Finite := ha.subset (fun _ hy => hy.1)
  have hg : MapsTo f B B := fun _ hy => ⟨hm hy.1,(h _ hy.1).trans hy.2⟩
  exact Subset.antisymm (h _ hx) (hitBack hb f hg (x:=x) ⟨hm hx,Subset.rfl⟩).2

theorem finite_rows (h : Bound S k) (x : α) : (row S x).Finite :=
  (h x).1.subset (row_sub S x)

theorem finite_cols (h : Bound S k) (x : α) : (col S x).Finite :=
  (h x).1.subset (at_col_sub S x)

theorem early_closure {x : α} (h : (R S x).Finite) :
    ∀ᶠ t in atBot, ∀ i, MapsTo (S.perm t i) (past S x) (past S x) := by
  have h₁ : ∀ᶠ t in atBot, ∀ z ∈ R S x, (∃ a, Run S a (t+1) x z) → z ∈ past S x := by
    apply h.eventually_all.mpr
    intro z _
    by_cases hz : z ∈ past S x
    · exact Eventually.of_forall fun _ _ => hz
    unfold past at hz
    simp only [mem_setOf_eq] at hz
    push_neg at hz
    obtain ⟨u,hu⟩ := hz
    filter_upwards [eventually_le_atBot (u-1)] with t ht
    rintro ⟨a,ha⟩
    exact (hu a (ha.join (.still (by omega)))).elim
  filter_upwards [h₁] with t ht i y hy
  obtain ⟨a,ha⟩ := hy t
  have hi := ha.join (.one t i y)
  exact ht _ hi.mem ⟨a,hi⟩

theorem late_closure {x : α} (h : (R S x).Finite) :
    ∀ᶠ t in atTop, ∀ i, MapsTo (S.perm t i) (R S x) (R S x) := by
  have h₁ : ∀ᶠ t in atTop, ∀ z ∈ R S x, ∃ a, Run S a t x z := by
    apply h.eventually_all.mpr
    rintro z ⟨a,b,g⟩
    filter_upwards [eventually_ge_atTop b] with t ht
    exact ⟨a,g.join (.still ht)⟩
  filter_upwards [h₁] with t ht i y hy
  obtain ⟨a,ha⟩ := ht y hy
  exact (ha.join (.one t i y)).mem

theorem early_rules {A : Set α} (h : A.Finite) (S : Steps α d) :
    ∀ᶠ t in atBot, ∀ y ∈ A, ∀ z ∈ A, ∀ i, S.perm t i y = z → R S z ⊆ R S y := by
  apply h.eventually_all.mpr
  intro y _
  apply h.eventually_all.mpr
  intro z _
  by_cases he : R S z ⊆ R S y
  · exact Eventually.of_forall fun _ _ _ => he
  obtain ⟨w,⟨a,b,g⟩,hn⟩ := not_subset.mp he
  filter_upwards [eventually_le_atBot (a-1)] with t ht i hi
  subst z
  exact (hn (((Run.one t i y).join (.still (show t+1 ≤ a by omega))).join g).mem).elim

theorem late_rules {A : Set α} (h : A.Finite) (S : Steps α d) :
    ∀ᶠ t in atTop, ∀ y ∈ A, ∀ z ∈ A, ∀ i, S.perm t i y = z →
      (before S z)ᶜ ⊆ (before S y)ᶜ := by
  apply h.eventually_all.mpr
  intro y _
  apply h.eventually_all.mpr
  intro z _
  by_cases he : before S y ⊆ before S z
  · exact Eventually.of_forall fun _ _ _ => compl_subset_compl.mpr he
  obtain ⟨w,⟨a,b,g⟩,hn⟩ := not_subset.mp he
  filter_upwards [eventually_ge_atTop b] with t ht i hi
  subst z
  exact (hn ((g.join (.still ht)).join (.one t i y)).mem).elim

theorem size_of_choices {A : Set α} (ha : A.Finite) {x : α} {t : ℤ} (S : Steps α d)
    (h : ∀ i, S.perm t i x ∈ A) : d ≤ A.ncard := by
  have g := ncard_le_ncard_of_injOn (s:=(univ : Set (Fin d))) (t:=A)
    (fun i => S.perm t i x) (fun i _ => h i) (S.distinct t x).injOn ha
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using g

theorem row_size (hb : Bound S k) (x : α) : d ≤ (row S x).ncard := by
  have hf := (hb x).1.subset (past_sub S x)
  obtain ⟨t,ht,hg⟩ := ((early_closure (hb x).1).and (early_rules hf S)).exists
  apply size_of_choices (finite_rows hb x) (x:=x) (t:=t) S
  intro i
  exact constant_perm hf _ (ht i) (R S) (fun y hy => hg y hy _ (ht i hy) i rfl) (has_past S x)

theorem col_size (hb : Bound S k) (x : α) : d ≤ (col S x).ncard := by
  have hf := (hb x).1
  obtain ⟨t,ht,hg⟩ := ((late_closure hf).and (late_rules hf S)).exists
  apply size_of_choices (finite_cols hb x) (x:=x) (t:=t) S
  intro i
  have g := constant_perm hf _ (ht i) (fun a => (before S a)ᶜ)
    (fun y hy => hg y hy _ (ht i hy) i rfl) (here S x)
  exact compl_injective g

end Sphere

#print axioms Sphere.hitBack
#print axioms Sphere.constant_perm
#print axioms Sphere.finite_rows
#print axioms Sphere.finite_cols
#print axioms Sphere.early_closure
#print axioms Sphere.late_closure
#print axioms Sphere.early_rules
#print axioms Sphere.late_rules
#print axioms Sphere.size_of_choices
#print axioms Sphere.row_size
#print axioms Sphere.col_size
