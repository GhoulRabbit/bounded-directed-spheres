import SphereStrip
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

/-! Two poles and three subdivided edges, twisted by arbitrary input permutations.
The second bit is true at a pole. The first bit selects the half of an arm. -/
abbrev Flag (α : Type*) := α × Bool × Fin 3 × Bool

def turn (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 2 else 0

theorem turn_three : ∀ i, turn (turn (turn i)) = i := by decide
theorem turn_fixed : ∀ i, turn i ≠ i := by decide

def twist (a b : Equiv.Perm α) (t : Bool) (i : Fin 3) : Equiv.Perm α :=
  if t then if i = 1 then a else if i = 2 then b else Equiv.refl _ else Equiv.refl _

def swapEnd (a b : Equiv.Perm α) : Flag α → Flag α
  | (x,t,i,false) => (twist a b t i x,t,i,true)
  | (x,t,i,true) => ((twist a b t i).symm x,t,i,false)

theorem swap_inv (a b : Equiv.Perm α) : Function.Involutive (swapEnd a b) := by
  rintro ⟨x,t,i,_|_⟩ <;> simp [swapEnd]

def rotate : Equiv.Perm (Flag α) where
  toFun
    | (x,t,i,false) => (x,!t,i,false)
    | (x,t,i,true) => (x,t,turn i,true)
  invFun
    | (x,t,i,false) => (x,!t,i,false)
    | (x,t,i,true) => (x,t,turn (turn i),true)
  left_inv := by rintro ⟨x,t,i,_|_⟩ <;> simp [turn_three]
  right_inv := by rintro ⟨x,t,i,_|_⟩ <;> simp [turn_three]

def theta (a b : Equiv.Perm α) : Pair (Flag α) where
  red := (swap_inv a b).toPerm
  blue := rotate
  rp := by
    intro u
    change swapEnd a b u ≠ u
    rcases u with ⟨x,t,i,_|_⟩ <;> simp [swapEnd]
  bp := by
    rintro ⟨x,t,i,_|_⟩
    · simp [rotate]
    · simp [rotate,turn_fixed]

def fibre : Flag α → Set (Flag α)
  | (x,_,i,false) => Set.range (fun u => (x,u,i,false))
  | (x,t,_,true) => Set.range (fun j => (x,t,j,true))

theorem fibre_small (x : α) (t : Bool) (i : Fin 3) :
    Cap 2 (fibre (x,t,i,false)) := by
  have hc : Cap 2 (Set.univ : Set Bool) :=
    ⟨finite_univ,by simp [ncard_univ,Nat.card_eq_fintype_card]⟩
  simpa only [image_univ,fibre] using cap_image hc (fun u => (x,u,i,false))

theorem fibre_pole (x : α) (t : Bool) (i : Fin 3) :
    Cap 3 (fibre (x,t,i,true)) := by
  simpa only [image_univ,fibre] using cap_image (cap_fin 3) (fun j => (x,t,j,true))

def thetaBlocks (a b : Equiv.Perm α) : Blocks (theta a b) where
  group := fibre
  inv := swap_inv a b
  within := by
    rintro ⟨x,t,i,_|_⟩
    · exact ⟨t,rfl⟩
    · exact ⟨i,rfl⟩
  same := by rintro ⟨x,t,i,_|_⟩ <;> rfl
  max := by
    rintro ⟨x,t,i,_|_⟩
    · exact cap_mono (fibre_small _ _ _) (by decide)
    · exact fibre_pole _ _ _
  both := by
    rintro ⟨x,t,i,_|_⟩
    · exact cap_add (fibre_small x t i) (fibre_pole (twist a b t i x) t i)
    · exact cap_add (fibre_pole x t i) (fibre_small ((twist a b t i).symm x) t i)

def examplePair (a b : Equiv.Perm α) := strip (theta a b)
theorem critical_spheres (a b : Equiv.Perm α) :
    Fwd (examplePair a b) 5 ∧ Bwd (examplePair a b) 6 := ⟨five (thetaBlocks a b),six (thetaBlocks a b)⟩

end Sphere

#print axioms Sphere.turn_three
#print axioms Sphere.turn_fixed
#print axioms Sphere.swap_inv
#print axioms Sphere.fibre_small
#print axioms Sphere.fibre_pole
#print axioms Sphere.critical_spheres
