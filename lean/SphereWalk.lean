import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.GroupTheory.Perm.Basic
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

/-- A time-indexed sequence of directed matchings in moving coordinates. -/
structure Steps (α : Type*) (d : ℕ) where
  perm : ℤ → Fin d → Equiv.Perm α
  distinct : ∀ t x, Function.Injective (fun i => perm t i x)
  idle : ∀ t x, ∃ i, perm t i x = x

inductive Run (S : Steps α d) : ℤ → ℤ → α → α → Prop
  | still {a b : ℤ} {x : α} (h : a ≤ b) : Run S a b x x
  | one (t : ℤ) (i : Fin d) (x : α) : Run S t (t+1) x (S.perm t i x)
  | join {a b c : ℤ} {x y z : α} : Run S a b x y → Run S b c y z → Run S a c x z

variable {S : Steps α d}

def R (S : Steps α d) (x : α) : Set α := {y | ∃ a b, Run S a b x y}

def past (S : Steps α d) (x : α) : Set α :=
  {y | ∀ t, ∃ a, Run S a t x y}

def before (S : Steps α d) (x : α) : Set α := {z | x ∈ R S z}

def row (S : Steps α d) (x : α) : Set α := {y | R S y = R S x}
def col (S : Steps α d) (x : α) : Set α := {y | before S y = before S x}

def Cap (k : ℕ) (s : Set α) : Prop := s.Finite ∧ s.ncard ≤ k
def Bound (S : Steps α d) (k : ℕ) := ∀ x, Cap k (R S x)
def Back (S : Steps α d) (k : ℕ) := ∀ x, Cap k (before S x)

theorem Run.order {a b : ℤ} {x y : α} (h : Run S a b x y) : a ≤ b := by
  induction h with
  | still h => exact h
  | one => omega
  | join _ _ ih jh => exact ih.trans jh

theorem Run.mem {a b : ℤ} {x y : α} (h : Run S a b x y) : y ∈ R S x := ⟨_,_,h⟩
theorem here (S : Steps α d) (x : α) : x ∈ R S x :=
  (Run.still (S:=S) (x:=x) (le_refl (0:ℤ))).mem

theorem at_edge (S : Steps α d) (t : ℤ) (i : Fin d) (x : α) : S.perm t i x ∈ R S x :=
  (Run.one t i x).mem

theorem has_past (S : Steps α d) (x : α) : x ∈ past S x :=
  fun t => ⟨t,.still le_rfl⟩

theorem past_sub (S : Steps α d) (x : α) : past S x ⊆ R S x := by
  intro y hy
  obtain ⟨a,h⟩ := hy 0
  exact h.mem

theorem at_row (S : Steps α d) (x : α) : x ∈ row S x := rfl
theorem at_col (S : Steps α d) (x : α) : x ∈ col S x := rfl

theorem row_sub (S : Steps α d) (x : α) : row S x ⊆ R S x := by
  intro y hy
  exact (show R S y = R S x from hy) ▸ here S y

theorem col_inside {x y : α} (h : y ∈ R S x) : col S y ⊆ R S x := by
  intro z hz
  change x ∈ before S z
  rwa [show before S z = before S y from hz]

theorem at_col_sub (S : Steps α d) (x : α) : col S x ⊆ R S x := col_inside (here S x)

theorem row_eq {x y : α} (h : y ∈ row S x) : row S y = row S x := by
  unfold row
  rw [show R S y = R S x from h]

theorem col_eq {x y : α} (h : y ∈ col S x) : col S y = col S x := by
  unfold col
  rw [show before S y = before S x from h]

theorem col_disj {x y : α} (h : col S x ≠ col S y) : Disjoint (col S x) (col S y) :=
  disjoint_left.mpr fun _ hx hy => h ((col_eq hx).symm.trans (col_eq hy))

theorem row_disj {x y : α} (h : row S x ≠ row S y) : Disjoint (row S x) (row S y) :=
  disjoint_left.mpr fun _ hx hy => h ((row_eq hx).symm.trans (row_eq hy))

theorem cap_subset {B A : Set α} {n : ℕ} (h : Cap n A) (i : B ⊆ A) : Cap n B :=
  ⟨h.1.subset i,(ncard_le_ncard i h.1).trans h.2⟩

end Sphere

#print axioms Sphere.Run.order
#print axioms Sphere.Run.mem
#print axioms Sphere.here
#print axioms Sphere.at_edge
#print axioms Sphere.has_past
#print axioms Sphere.past_sub
#print axioms Sphere.at_row
#print axioms Sphere.at_col
#print axioms Sphere.row_sub
#print axioms Sphere.col_inside
#print axioms Sphere.at_col_sub
#print axioms Sphere.row_eq
#print axioms Sphere.col_eq
#print axioms Sphere.col_disj
#print axioms Sphere.row_disj
#print axioms Sphere.cap_subset
