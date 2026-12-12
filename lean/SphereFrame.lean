import SphereColumns
import SphereRadius
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

structure Coloring (α : Type*) (d : ℕ) where
  map : Fin d → Equiv.Perm α
  first : Fin d
  inj : ∀ x, Function.Injective (fun i => map i x)

def arc (A : Coloring α d) (x y : α) : Prop := ∃ i, A.map i x = y
def undir (A : Coloring α d) (x y : α) : Prop := arc A x y ∨ arc A y x
def Fwd (A : Coloring α d) (k : ℕ) :=
  ∀ x n, Cap k {y | Path (arc A) n x y}
def Bwd (A : Coloring α d) (k : ℕ) :=
  ∀ y n, Cap k {x | Path (arc A) n x y}

def frame (A : Coloring α d) (j : ℤ) : Equiv.Perm α := (A.map A.first) ^ j

theorem frame_zero (A : Coloring α d) (x : α) : frame A 0 x = x := by
  simp [frame]

theorem frame_step (A : Coloring α d) (j : ℤ) (x : α) :
    frame A (j+1) x = A.map A.first (frame A j x) := by
  unfold frame
  rw [add_comm j,zpow_add,zpow_one]
  rfl

def moving (A : Coloring α d) : Steps α d where
  perm t i := (frame A t).trans ((A.map i).trans (frame A (t+1)).symm)
  distinct := by
    intro t x i j h
    exact A.inj (frame A t x) ((frame A (t+1)).symm.injective h)
  idle := by
    intro t x
    refine ⟨A.first,?_⟩
    change (frame A (t+1)).symm (A.map A.first (frame A t x)) = x
    rw [← frame_step,Equiv.symm_apply_apply]

variable {A : Coloring α d} {x y z : α} {a b : ℤ} {k : ℕ}

theorem moving_step (A : Coloring α d) (t : ℤ) (i : Fin d) (x : α) :
    frame A (t+1) ((moving A).perm t i x) = A.map i (frame A t x) :=
  Equiv.apply_symm_apply _ _

theorem Path.append {E : α → α → Prop} {n m : ℕ} (g : Path E n x y)
    (e : Path E m y z) : Path E (n+m) x z := by
  induction g with
  | nil => simpa using e
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih e)

theorem frame_path (A : Coloring α d) (x : α) (a : ℤ) (n : ℕ) :
    Path (arc A) n (frame A a x) (frame A (a+n) x) := by
  induction n generalizing a with
  | zero => simp only [Nat.cast_zero,add_zero];exact .nil _
  | succ n ih =>
    rw [show a + ↑(n+1) = a+1+↑n by omega]
    exact .step ⟨A.first,(frame_step A a x).symm⟩ (ih (a+1))

theorem read_run (h : Run (moving A) a b x y) :
    Path (arc A) (b-a).toNat (frame A a x) (frame A b y) := by
  induction h with
  | @still a b x h =>
    have g := frame_path A x a (b-a).toNat
    rwa [show a + ((b-a).toNat:ℤ) = b by omega] at g
  | one t i x =>
    rw [show (t+1-t).toNat = 0+1 by omega]
    exact .step ⟨i,(moving_step A t i x).symm⟩ (.nil _)
  | @join a b c x y z f g ih jh =>
    have := f.order
    have := g.order
    rw [show (c-a).toNat = (b-a).toNat + (c-b).toNat by omega]
    exact ih.append jh

theorem common_run {S : Steps α d} (s t : α → α) (T : Finset α)
    (h : ∀ x ∈ T, t x ∈ R S (s x)) : ∃ a b, ∀ x ∈ T, Run S a b (s x) (t x) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert x T _ ih =>
    obtain ⟨a,b,g⟩ := ih fun z hz => h _ (Finset.mem_insert_of_mem hz)
    obtain ⟨i,j,f⟩ := h x (Finset.mem_insert_self _ _)
    refine ⟨min a i,max b j,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h'
    · exact (Run.still (min_le_right _ _)).join (f.join (.still (le_max_right _ _)))
    · exact (Run.still (min_le_left _ _)).join ((g z h').join (.still (le_max_left _ _)))

theorem fwd_bound (h : Fwd A k) : Bound (moving A) k := by
  intro x
  apply cap_check
  intro T ht
  obtain ⟨a,b,g⟩ := common_run (S:=moving A) (fun _ => x) id T ht
  have hsub : frame A b '' (T : Set α) ⊆ {y | Path (arc A) (b-a).toNat (frame A a x) y} := by
    rintro _ ⟨y,hy,rfl⟩
    exact read_run (g y hy)
  have hg := (cap_subset (h _ _) hsub).2
  rw [ncard_image_of_injective _ (frame A b).injective] at hg
  simpa using hg

theorem bwd_bound (h : Bwd A k) : Back (moving A) k := by
  intro y
  apply cap_check
  intro T ht
  obtain ⟨a,b,g⟩ := common_run (S:=moving A) id (fun _ => y) T ht
  have hsub : frame A a '' (T : Set α) ⊆ {x | Path (arc A) (b-a).toNat x (frame A b y)} := by
    rintro _ ⟨x,hx,rfl⟩
    exact read_run (g x hx)
  have hg := (cap_subset (h _ _) hsub).2
  rw [ncard_image_of_injective _ (frame A a).injective] at hg
  simpa using hg

end Sphere

#print axioms Sphere.frame_zero
#print axioms Sphere.frame_step
#print axioms Sphere.moving_step
#print axioms Sphere.Path.append
#print axioms Sphere.frame_path
#print axioms Sphere.read_run
#print axioms Sphere.common_run
#print axioms Sphere.fwd_bound
#print axioms Sphere.bwd_bound
