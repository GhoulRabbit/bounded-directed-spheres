import SphereFrame
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

/-! Two permutations used on opposite sides of a single change of level. -/
variable {p q : Equiv.Perm α}
def level (p q : Equiv.Perm α) (i : Fin 2) (j : ℤ) : Equiv.Perm α :=
  if i = 0 then Equiv.refl _ else if j < 0 then p else q

def up (p q : Equiv.Perm α) (i : Fin 2) : Equiv.Perm (α × ℤ) where
  toFun z := (level p q i z.2 z.1,z.2+1)
  invFun z := ((level p q i (z.2-1)).symm z.1,z.2-1)
  left_inv := by rintro ⟨x,t⟩;simp
  right_inv := by rintro ⟨x,t⟩;simp

theorem up_zero (p q : Equiv.Perm α) (x : α) (t : ℤ) : up p q 0 (x,t) = (x,t+1) := by
  simp [up,level]

theorem up_one (p q : Equiv.Perm α) (x : α) (t : ℤ) :
    up p q 1 (x,t) = (if t < 0 then p x else q x,t+1) := by
  by_cases h : t < 0 <;> simp [up,level,h]

structure Pair (α : Type*) where
  red : Equiv.Perm α
  blue : Equiv.Perm α
  rp : ∀ x, red x ≠ x
  bp : ∀ x, blue x ≠ x

def strip (F : Pair α) : Coloring (α × ℤ) 2 where
  map := up F.red F.blue
  first := 0
  inj := by
    rintro ⟨x,t⟩ i j h
    have c : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
    rcases c i with rfl | rfl <;> rcases c j with rfl | rfl <;> try rfl
    all_goals
      dsimp only at h
      rw [up_one,up_zero] at h
      have hh := congrArg Prod.fst h
      split at hh
      · exact ((F.rp x) (by first | exact hh | exact hh.symm)).elim
      · exact ((F.bp x) (by first | exact hh | exact hh.symm)).elim

theorem strip_arc {F : Pair α} {x y : α} {t u : ℤ}
    (h : arc (strip F) (x,t) (y,u)) :
    u = t+1 ∧ (y = x ∨ y = if t < 0 then F.red x else F.blue x) := by
  obtain ⟨i,e⟩ := h
  change up F.red F.blue i (x,t) = (y,u) at e
  rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) i with rfl|rfl
  · rw [up_zero] at e
    exact ⟨(congrArg Prod.snd e).symm,Or.inl (congrArg Prod.fst e).symm⟩
  · rw [up_one] at e
    exact ⟨(congrArg Prod.snd e).symm,Or.inr (congrArg Prod.fst e).symm⟩

theorem height {F : Pair α} {x y : α × ℤ} {n : ℕ}
    (h : Path (arc (strip F)) n x y) : y.2 = x.2 + n := by
  induction h with
  | nil => simp
  | @step a b c m h _ ih =>
    have h' : b.2 = a.2+1 := (strip_arc (x:=a.1) (y:=b.1) h).1
    omega

theorem no_cycle {F : Pair α} {x : α × ℤ} {n : ℕ}
    (h : Path (arc (strip F)) n x x) : n = 0 := by
  have := height h
  omega

def two (p : Equiv.Perm α) (x : α) : Set α := {y | y = x ∨ y = p x}

theorem two_cap (p : Equiv.Perm α) (x : α) : Cap 2 (two p x) :=
  cap_add (cap_single x) (cap_single (p x))

structure Blocks (F : Pair α) where
  group : α → Set α
  inv : ∀ x, F.red (F.red x) = x
  within : ∀ x, x ∈ group x
  same : ∀ x, group (F.blue x) = group x
  max : ∀ x, Cap 3 (group x)
  both : ∀ x, Cap 5 (group x ∪ group (F.red x))

theorem split_run {F : Pair α} (U : Blocks F) {x y : α × ℤ} {n : ℕ}
    (h : Path (arc (strip F)) n x y) :
    ∃ z ∈ two F.red x.1, U.group z = U.group y.1 ∧ (0 ≤ x.2 → z = x.1) := by
  induction h with
  | nil => exact ⟨_,Or.inl rfl,rfl,fun _ => rfl⟩
  | @step a b c m h _ ih =>
    obtain ⟨z,hz,he,ht⟩ := ih
    obtain ⟨g,w⟩ := strip_arc (x:=a.1) (y:=b.1) h
    by_cases ha : a.2 < 0
    · rw [if_pos ha] at w
      refine ⟨z,?_,he,fun h => (not_le.mpr ha h).elim⟩
      rcases w with w|w
      · rwa [← w]
      · change z = b.1 ∨ z = F.red b.1 at hz
        rw [w,U.inv] at hz
        exact hz.symm
    · rw [if_neg ha] at w
      rw [ht (by omega)] at he
      refine ⟨_,Or.inl rfl,?_,fun _ => rfl⟩
      rcases w with w|w
      · rwa [w] at he
      · rwa [w,U.same] at he

theorem five {F : Pair α} (U : Blocks F) : Fwd (strip F) 5 := by
  intro x n
  apply cap_subset (cap_image (U.both x.1) (fun w => (w,x.2+n)))
  intro y hy
  obtain ⟨z,hz,e,_⟩ := split_run U (show Path (arc (strip F)) n x y from hy)
  have g := U.within y.1
  rw [← e] at g
  refine ⟨y.1,?_,Prod.ext rfl (height hy).symm⟩
  rcases hz with rfl|rfl
  · exact Or.inl g
  · exact Or.inr g

theorem six {F : Pair α} (U : Blocks F) : Bwd (strip F) 6 := by
  intro y n
  have hg := cap_bi (f:=two F.red) (U.max y.1) (fun z _ => two_cap F.red z)
  apply cap_subset (cap_image hg (fun w => (w,y.2-n)))
  intro x hx
  obtain ⟨z,hz,e,_⟩ := split_run U (show Path (arc (strip F)) n x y from hx)
  have g := U.within z
  rw [e] at g
  have h := height hx
  refine ⟨x.1,mem_biUnion g ?_,Prod.ext rfl (show y.2-n = x.2 by omega)⟩
  rcases hz with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (U.inv _).symm

end Sphere

#print axioms Sphere.up_zero
#print axioms Sphere.up_one
#print axioms Sphere.strip_arc
#print axioms Sphere.height
#print axioms Sphere.no_cycle
#print axioms Sphere.two_cap
#print axioms Sphere.split_run
#print axioms Sphere.five
#print axioms Sphere.six
