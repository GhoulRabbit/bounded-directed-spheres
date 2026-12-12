import SphereFlow
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {k : ℕ} {B C D : Set α} {x y : α}

/-! Count irreversible arrivals on a finite cut by transporting all points at once. -/

def border (S : Steps α d) (A : Set α) : Set α :=
  {x ∈ A | ∃ y ∈ R S x, y ∉ A}

def trapped (S : Steps α d) (A : Set α) : Set (Ticket α d) :=
  {q | (∀ a x, Run S a q.1 x q.2.2 → x ∉ A) ∧
    (∀ b y, Run S (q.1+1) b (arrival S q).2.2 y → y ∈ A)}

def seq (S : Steps α d) (a : ℤ) (i : Fin d) : ℕ → Equiv.Perm α
  | 0 => Equiv.refl _
  | n+1 => (seq S a i n).trans (S.perm (a+n) i)

def ride (S : Steps α d) (a : ℤ) (i : Fin d) (t : ℤ) := seq S a i (t-a).toNat

theorem ride_start (S : Steps α d) (a : ℤ) (i : Fin d) (x : α) : ride S a i a x = x := by
  simp [ride,seq]

theorem ride_next (S : Steps α d) (a t : ℤ) (i : Fin d) (x : α) (ht : a ≤ t) :
    ride S a i (t+1) x = S.perm t i (ride S a i t x) := by
  unfold ride
  rw [show (t+1-a).toNat = (t-a).toNat + 1 by omega,seq]
  simp only [Equiv.trans_apply,show a+↑(t-a).toNat = t by omega]

theorem rides (S : Steps α d) {a t u : ℤ} (i : Fin d) (x : α) (ht : a ≤ t) (hu : t ≤ u) :
    Run S t u (ride S a i t x) (ride S a i u x) := by
  have h : ∀ n : ℕ, Run S t (t+n) (ride S a i t x) (ride S a i (t+n) x) := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero,add_zero]; exact .still le_rfl
    | succ n ih =>
      rw [show t + ↑(n+1) = t+↑n+1 by omega,ride_next S a _ i x (by omega)]
      exact ih.join (.one _ _ _)
  have g := h (u-t).toNat
  rwa [show t+↑(u-t).toNat = u by omega] at g

def label (S : Steps α d) (a : ℤ) (q : Ticket α d) : Fin d × α :=
  (q.2.1,(ride S a q.2.1 q.1).symm q.2.2)

theorem origin (S : Steps α d) (a : ℤ) (q : Ticket α d) :
    ride S a (label S a q).1 q.1 (label S a q).2 = q.2.2 :=
  Equiv.apply_symm_apply _ _

theorem lands (S : Steps α d) (a : ℤ) (q : Ticket α d) (h : a ≤ q.1) :
    ride S a (label S a q).1 (q.1+1) (label S a q).2 = (arrival S q).2.2 := by
  rw [ride_next _ _ _ _ _ h,origin]
  rfl

theorem label_time {A : Set α} {p q : Ticket α d} {a : ℤ}
    (hp : p ∈ trapped S A) (hq : q ∈ trapped S A)
    (h : a ≤ p.1) (e : label S a p = label S a q) : p.1 ≥ q.1 := by
  by_contra! hlt
  have w := rides S (label S a p).1 (label S a p).2
    (show a ≤ p.1+1 by omega) (show p.1+1 ≤ q.1 by omega)
  rw [lands S a p h,e,origin] at w
  exact hq.1 _ _ (.still le_rfl) (hp.2 _ _ w)

theorem label_inj {A : Set α} {a : ℤ} {T : Set (Ticket α d)}
    (ht : T ⊆ trapped S A) (lo : ∀ p ∈ T, a ≤ p.1) : InjOn (label S a) T := by
  intro p hp q hq e
  have h := le_antisymm (label_time (ht hq) (ht hp) (lo _ hq) e.symm)
    (label_time (ht hp) (ht hq) (lo _ hp) e)
  have g := origin S a p
  rw [h,e,origin] at g
  have he := congrArg Prod.fst e
  exact Prod.ext h (Prod.ext he g.symm)

theorem difference_cap {A : Set α} (hf : A.Finite) (hb : Cap k (border S A)) {a b : ℤ}
    (hh : a ≤ b) (i : Fin d) : Cap k ((ride S a i b ⁻¹' A) \ A) := by
  let p := ride S a i b
  have e := Classical.choice (exchange hf p)
  have f : (p ⁻¹' A).Finite := hf.preimage p.injective.injOn
  have g : A \ (p ⁻¹' A) ⊆ border S A := by
    rintro x ⟨hx,hn⟩
    have run := rides S i x (show a ≤ a from le_rfl) hh
    rw [ride_start] at run
    exact ⟨hx,_,run.mem,hn⟩
  have j : ((p ⁻¹' A) \ A).ncard = (A \ (p ⁻¹' A)).ncard := by
    simpa only [← ncard_univ,ncard_coe] using Nat.card_congr e
  exact ⟨f.diff,j.le.trans (cap_subset hb g).2⟩

theorem cut_bound {A : Set α} (hf : A.Finite) (hb : Cap k (border S A)) :
    Cap (d*k) (trapped S A) := by
  apply cap_check
  intro T ht
  have hf' := T.finite_toSet.image (fun q => q.1)
  obtain ⟨a,ha⟩ := hf'.bddBelow
  obtain ⟨t,hu⟩ := hf'.bddAbove
  let b := max a (t+1)
  have lo : ∀ p ∈ (T : Set (Ticket α d)), a ≤ p.1 :=
    fun p hp => ha ⟨p,hp,rfl⟩
  let pool := fun i => (fun x => (i,x)) '' ((ride S a i b ⁻¹' A) \ A)
  have cap : Cap (d*k) (⋃ i ∈ (univ : Set (Fin d)), pool i) :=
    cap_bi (cap_fin d) (fun i _ => cap_image (difference_cap hf hb (le_max_left a _) i) _)
  have sub : label S a '' (T : Set (Ticket α d)) ⊆ ⋃ i ∈ univ, pool i := by
    rintro _ ⟨q,hq,rfl⟩
    have hq' := lo q hq
    have hq'' : q.1 ≤ t := hu ⟨q,hq,rfl⟩
    have top : q.1+1 ≤ b := by dsimp [b];omega
    let z := label S a q
    have l := rides S z.1 z.2 (show a ≤ a from le_rfl) hq'
    have r := rides S z.1 z.2 (show a ≤ q.1+1 by omega) top
    dsimp only [z] at l r
    rw [ride_start,origin] at l
    rw [lands _ _ _ hq'] at r
    exact mem_biUnion (mem_univ z.1) ⟨z.2,⟨(ht hq).2 _ _ r,(ht hq).1 _ _ l⟩,rfl⟩
  have g := (cap_subset cap sub).2
  rw [ncard_image_of_injOn (label_inj ht lo)] at g
  simpa using g

end Sphere

#print axioms Sphere.ride_start
#print axioms Sphere.ride_next
#print axioms Sphere.rides
#print axioms Sphere.origin
#print axioms Sphere.lands
#print axioms Sphere.label_time
#print axioms Sphere.label_inj
#print axioms Sphere.difference_cap
#print axioms Sphere.cut_bound
