import SphereColumns
import SphereCard
open Set Filter
namespace Sphere
variable {α : Type*} {d : ℕ}
variable {S : Steps α d} {k : ℕ} {B C D : Set α} {x y : α}

theorem empty_of {E : Set α} (h : ∀ z, z ∉ E) : E = ∅ :=
  Subset.antisymm (fun z hz => (h z hz).elim) (empty_subset _)

structure One (S : Steps α d) (B C : Set α) : Prop extends Link S B C where
  zero : share S C B = ∅

theorem crosses (h : Bound S (2*d)) (b : IsCol S B) (c : IsCol S C)
    (hx : x ∈ B) (hy : y ∈ C) (hne : B ≠ C) (r : y ∈ R S x) :
    x ∈ share S B C := by
  have hd : 0 < d := by obtain ⟨i,_⟩ := S.idle 0 x;exact Nat.zero_lt_of_lt i.isLt
  exact ⟨hx,narrow_cover h (by omega) b c hne (b.self hx) (c.sub hy r)⟩

theorem One.full_share (o : One S B C) (h : Bound S (2*d)) : share S B C = B := by
  have g := share_total h o.toLink
  rw [o.zero,ncard_empty,Nat.add_zero] at g
  apply eq_of_subset_of_ncard_le (share_sub _ _ _) _ (o.left.cap h).1
  rwa [o.exact_size h]

theorem One.out (o : One S B C) (h : Bound S (2*d)) (hx : x ∈ B) :
    R S x = B ∪ C := (show x ∈ share S B C by rwa [o.full_share h]).2

theorem One.exit (o : One S B C) (h : Bound S (2*d)) (hx : x ∈ B) (hy : y ∈ R S x)
    (hn : y ∉ B) : y ∈ C := by
  rw [o.out h hx] at hy
  exact hy.resolve_left hn

theorem One.no_return (o : One S B C) (h : Bound S (2*d))
    (hx : x ∈ B) (hy : y ∈ C) (r : x ∈ R S y) : False := by
  have a := crosses h o.right o.left hy hx o.ne.symm r
  rw [o.zero] at a
  exact a

theorem One.incoming (o : One S B C) (h : Bound S (2*d))
    (hx : x ∉ B) (hy : y ∈ B) (r : y ∈ R S x) : One S (col S x) B := by
  have b : IsCol S (col S x) := ⟨x,rfl⟩
  have hn : col S x ≠ B := fun e => hx (e ▸ at_col S x)
  have g := crosses h b o.left (at_col S x) hy hn r
  let l : Link S (col S x) B := ⟨b,o.left,hn,x,g.2⟩
  refine ⟨l,empty_of ?_⟩
  intro z hz
  have e : C = col S x := distinct_joint o.toLink l.rev ((o.out h hz.1).symm.trans hz.2)
  exact o.no_return h hy (e.symm ▸ at_col S x) r

theorem One.unique (o : One S B C) (l : Link S B D) (h : Bound S (2*d))
    (hne : D ≠ C) : share S B D = ∅ := by
  have hd := share_disjoint l o.toLink hne
  rw [o.full_share h] at hd
  exact empty_of fun _ hy => disjoint_left.mp hd hy hy.1

def event (S : Steps α d) (B C : Set α) : Set (ℤ × Fin d × α) :=
  {q | q.2.2 ∈ B ∧ S.perm q.1 q.2.1 q.2.2 ∈ C}

theorem run_stays {a b : ℤ} (r : Run S a b x y)
    (hc : ∀ t i, MapsTo (S.perm t i) B B) (hx : x ∈ B) : y ∈ B := by
  induction r with
  | still => exact hx
  | one t i x => exact hc t i hx
  | join _ _ ih jh => exact jh (ih hx)

theorem One.exists_event (o : One S B C) (h : Bound S (2*d)) :
    (event S B C).Nonempty := by
  by_contra he
  have hc : ∀ t i, MapsTo (S.perm t i) B B := by
    intro t i x hx
    by_contra hn
    exact he ⟨(t,i,x),hx,o.exit h hx (at_edge _ _ _ _) hn⟩
  obtain ⟨x,hx⟩ := o.left
  obtain ⟨y,hy⟩ := o.right
  have b : x ∈ B := hx ▸ at_col _ _
  have c : y ∈ C := hy ▸ at_col _ _
  have g : y ∈ R S x := by rw [o.out h b];exact Or.inr c
  obtain ⟨a,t,hr⟩ := g
  exact disjoint_left.mp o.sep (run_stays hr hc b) c

end Sphere

#print axioms Sphere.empty_of
#print axioms Sphere.crosses
#print axioms Sphere.One.full_share
#print axioms Sphere.One.out
#print axioms Sphere.One.exit
#print axioms Sphere.One.no_return
#print axioms Sphere.One.incoming
#print axioms Sphere.One.unique
#print axioms Sphere.run_stays
#print axioms Sphere.One.exists_event
