import SphereCard
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}

/-! A finite budget for non-backtracking walks. -/
open scoped Classical
variable {E : α → α → Prop} {p f : α → α → ℕ} {m k : ℕ} {x a y : α}

def Allows (E : α → α → Prop) (p f : α → α → ℕ) (m : ℕ)
    (a x : α) (u v : ℕ) : Prop :=
  1 ≤ u+v ∧ ∀ T : Finset α, (∀ z ∈ T, z ≠ a ∧ E x z) →
    (∑ z ∈ T, p x z) ≤ u ∧ (∑ z ∈ T, f x z) ≤ u*m + v

structure Law (E : α → α → Prop) (p f : α → α → ℕ) (k m : ℕ) : Prop where
  root : ∀ x, Allows E p f m x x k 0
  next : ∀ a x, E a x → Allows E p f m a x (p a x) (f a x)

def shell (E : α → α → Prop) (a x : α) : ℕ → Set α
  | 0 => {x}
  | n+1 => ⋃ y ∈ {z | z ≠ a ∧ E x z}, shell E x y n

theorem neighbors {u v : ℕ} (h : Law E p f k m) (b : Allows E p f m a x u v) :
    Cap (u + (u*m + v)) {z | z ≠ a ∧ E x z} := by
  apply cap_check
  intro T hT
  obtain ⟨g,j⟩ := b.2 T hT
  calc
    _ = ∑ _z ∈ T, 1 := by simp
    _ ≤ ∑ z ∈ T, (p x z + f x z) := Finset.sum_le_sum fun z hz => (h.next x z (hT hz).2).1
    _ ≤ _ := by rw [Finset.sum_add_distrib];exact Nat.add_le_add g j

theorem shell_bound (h : Law E p f k m) (n : ℕ) {u v : ℕ} (b : Allows E p f m a x u v) :
    Cap (u*(n*m+1)+v) (shell E a x n) := by
  induction n generalizing a x u v with
  | zero =>
    rw [shell]
    exact cap_mono (cap_single x) (by simpa using b.1)
  | succ n ih =>
    let C := {z | z ≠ a ∧ E x z}
    have hs : C.Finite := (neighbors h b).1
    let T := hs.toFinset
    have he : ∀ z, z ∈ T ↔ z ≠ a ∧ E x z := fun _ => hs.mem_toFinset
    have hh : ∀ z ∈ T, Cap (p x z * (n*m+1) + f x z) (shell E x z n) :=
      fun z hz => ih (h.next x z ((he z).mp hz).2)
    have gg := cap_sum (w:=fun z => p x z*(n*m+1)+f x z) (f:=fun z => shell E x z n) hh
    simp only [T,Set.Finite.mem_toFinset] at gg
    rw [shell]
    apply cap_mono gg
    obtain ⟨j,l⟩ := b.2 T (fun z hz => (he z).mp hz)
    rw [Finset.sum_add_distrib,← Finset.sum_mul]
    apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right (n*m+1) j) l)
    rw [Nat.succ_mul,show n*m+m+1 = (n*m+1)+m by omega,Nat.mul_add u (n*m+1)]
    exact le_of_eq (Nat.add_assoc _ _ _).symm

inductive Path (E : α → α → Prop) : ℕ → α → α → Prop
  | nil (x : α) : Path E 0 x x
  | step {x y z : α} {n : ℕ} (h : E x y) (p : Path E n y z) : Path E (n+1) x z

def ball (E : α → α → Prop) (x : α) (n : ℕ) : Set α :=
  {y | ∃ r ≤ n, Path E r x y}

theorem shortest {n : ℕ} (r : Path E n x y) (h : ∀ j < n, ¬ Path E j x y)
    (g : ∀ j < n, ¬ Path E j a y) : y ∈ shell E a x n := by
  induction r generalizing a with
  | nil => simp [shell]
  | @step x z y n e t ih =>
    have hne : z ≠ a := by rintro rfl;exact g _ (Nat.lt_succ_self _) t
    rw [shell]
    refine mem_biUnion (show z ∈ {q | q ≠ a ∧ E x q} from ⟨hne,e⟩) ?_
    exact ih (fun j hj s => h _ (Nat.succ_lt_succ hj) (.step e s)) (fun j hj => h _ (by omega))

theorem ball_bound (h : Law E p f k m) (x : α) (n : ℕ) :
    Cap ((n+1)*(k*(n*m+1))) (ball E x n) := by
  have hg : Cap (n+1) {j | j < n+1} :=
    ⟨finite_lt_nat _,by rw [ncard_eq_toFinset_card _ (finite_lt_nat _)]
                        have e : (finite_lt_nat (n+1)).toFinset = Finset.range (n+1) := by ext; simp
                        rw [e,Finset.card_range]⟩
  have sub : ball E x n ⊆ ⋃ j ∈ {j | j < n+1}, shell E x x j := by
    rintro y ⟨r,hr,t⟩
    let g : ∃ j, Path E j x y := ⟨r,t⟩
    have hmin : ∀ i < Nat.find g, ¬Path E i x y := fun _ => Nat.find_min g
    have hn : Nat.find g ≤ n := (Nat.find_min' g t).trans hr
    exact mem_biUnion (show Nat.find g ∈ {j | j < n+1} from Nat.lt_succ_of_le hn)
      (shortest (Nat.find_spec g) hmin hmin)
  apply cap_subset _ sub
  apply cap_bi hg
  intro j hj
  apply cap_mono (shell_bound h j (h.root x))
  rw [Nat.add_zero]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj)) _)

end Sphere

#print axioms Sphere.neighbors
#print axioms Sphere.shell_bound
#print axioms Sphere.shortest
#print axioms Sphere.ball_bound
