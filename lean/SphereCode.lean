import SphereChange
import SphereTheta
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

open Relation
variable {a b : Equiv.Perm α}
def base (a b : Equiv.Perm α) := EqvGen (fun x y => a x = y ∨ b x = y)
def anchor (x : α) : Flag α := (x,false,0,true)

theorem around (a b : Equiv.Perm α) (x : α) (t : Bool) (i : Fin 3) :
    linked (theta a b) (x,t,0,true) (x,t,i,true) := by
  have mv (j : Fin 3) : linked (theta a b) (x,t,j,true) (x,t,turn j,true) :=
    blue_move (theta a b) (x,t,j,true)
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl
  · exact EqvGen.refl _
  · exact mv 0
  · exact (mv 0).trans (mv 1)

theorem to_middle (a b : Equiv.Perm α) (x : α) (t : Bool) (i : Fin 3) :
    linked (theta a b) (anchor x) (x,t,i,false) := by
  have g : linked (theta a b) (x,false,i,true) (x,false,i,false) :=
    red_move (theta a b) (x,false,i,true)
  have h := (around a b x false i).trans g
  cases t
  · exact h
  · exact h.trans (blue_move (theta a b) (x,false,i,false))

theorem cross_arm (a b : Equiv.Perm α) (x : α) (i : Fin 3) :
    linked (theta a b) (anchor x) (twist a b true i x,true,i,true) :=
  (to_middle a b x true i).trans (red_move (theta a b) (x,true,i,false))

theorem at_base (a b : Equiv.Perm α) (z : Flag α) :
    linked (theta a b) (anchor z.1) z := by
  rcases z with ⟨x,t,i,_|_⟩
  · exact to_middle a b x t i
  cases t
  · exact around a b x false i
  · have h : linked (theta a b) (anchor x) (x,true,0,true) := cross_arm a b x 0
    exact h.trans (around a b x true i)

theorem loop_arm (a b : Equiv.Perm α) (x : α) (i : Fin 3) :
    linked (theta a b) (anchor x) (anchor (twist a b true i x)) :=
  (cross_arm a b x i).trans (at_base a b (_,true,i,true)).symm

theorem realizes {x y : α} (h : base a b x y) : linked (theta a b) (anchor x) (anchor y) := by
  induction h with
  | rel x y g =>
    rcases g with rfl|rfl
    · exact loop_arm a b x 1
    · exact loop_arm a b x 2
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem base_twist (a b : Equiv.Perm α) (x : α) (t : Bool) (i : Fin 3) :
    base a b x (twist a b t i x) := by
  unfold twist
  split
  · split
    · exact .rel _ _ (Or.inl rfl)
    · split
      · exact .rel _ _ (Or.inr rfl)
      · exact .refl _
  · exact .refl _

theorem red_base (a b : Equiv.Perm α) (x : Flag α) :
    base a b x.1 ((theta a b).red x).1 := by
  rcases x with ⟨x,t,i,_|_⟩
  · exact base_twist a b x t i
  · have g := base_twist a b ((twist a b t i).symm x) t i
    rw [Equiv.apply_symm_apply] at g
    exact .symm _ _ g

theorem reflects {x y : Flag α × ℤ} (h : connected (theta a b) x y) :
    base a b x.1.1 y.1.1 := by
  induction h with
  | rel x y g =>
    obtain ⟨_,e⟩ := strip_arc (x:=x.1) (y:=y.1) g
    rcases e with e|e
    · rw [e]
      exact .refl _
    · rw [e]
      split
      · exact red_base a b _
      · rcases x with ⟨⟨x,t,i,_|_⟩,j⟩ <;> exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem arbitrary_pair (a b : Equiv.Perm α) (x y : Flag α × ℤ) :
    connected (theta a b) x y ↔ base a b x.1.1 y.1.1 :=
  ⟨reflects,fun h => all_levels
    ((at_base a b x.1).symm.trans ((realizes h).trans (at_base a b y.1)))⟩

end Sphere

#print axioms Sphere.around
#print axioms Sphere.to_middle
#print axioms Sphere.cross_arm
#print axioms Sphere.at_base
#print axioms Sphere.loop_arm
#print axioms Sphere.realizes
#print axioms Sphere.base_twist
#print axioms Sphere.red_base
#print axioms Sphere.reflects
#print axioms Sphere.arbitrary_pair
