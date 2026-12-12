import SphereStrip
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

open Relation

def connected (F : Pair α) := EqvGen (arc (strip F))
def linked (F : Pair α) (x y : α) : Prop := connected F (x,0) (y,0)

variable {F : Pair α} {x y z : α}

theorem upLink (F : Pair α) (x : α) (t : ℤ) : connected F (x,t) (x,t+1) :=
  .rel _ _ ⟨0,up_zero _ _ _ _⟩

theorem change (F : Pair α) (x : α) (t : ℤ) : connected F (x,0) (x,t) := by
  induction t using Int.induction_on with
  | hz => exact .refl _
  | hp i ih => exact EqvGen.trans _ _ _ ih (upLink F x _)
  | hn i ih =>
    have j := upLink F x (-(i:ℤ)-1)
    rw [sub_add_cancel] at j
    exact EqvGen.trans _ _ _ ih (EqvGen.symm _ _ j)

theorem color_move (F : Pair α) (x : α) (t : ℤ) :
    linked F x (if t < 0 then F.red x else F.blue x) :=
  EqvGen.trans _ _ _ (change F x t)
    (EqvGen.trans _ _ _ (.rel _ _ ⟨1,up_one _ _ _ _⟩) (EqvGen.symm _ _ (change F _ (t+1))))

theorem red_move (F : Pair α) (x : α) : linked F x (F.red x) := by
  simpa using color_move F x (-1)
theorem blue_move (F : Pair α) (x : α) : linked F x (F.blue x) := by
  simpa using color_move F x 0

theorem linked.trans (h : linked F x y) (g : linked F y z) : linked F x z :=
  EqvGen.trans _ _ _ h g
theorem linked.symm (h : linked F x y) : linked F y x :=
  EqvGen.symm _ _ h

theorem all_levels {x y : α × ℤ} (h : linked F x.1 y.1) : connected F x y :=
  EqvGen.trans _ _ _ (EqvGen.symm _ _ (change F x.1 x.2)) (EqvGen.trans _ _ _ h (change F y.1 y.2))

end Sphere

#print axioms Sphere.upLink
#print axioms Sphere.change
#print axioms Sphere.color_move
#print axioms Sphere.red_move
#print axioms Sphere.blue_move
#print axioms Sphere.linked.trans
#print axioms Sphere.linked.symm
#print axioms Sphere.all_levels
