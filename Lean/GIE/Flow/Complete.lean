module

public import GIE.Flow.Transfer

@[expose] public section

/-! # All free exits and an exact t-path linkage -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {R : V → V → Prop} {X Y S T P Q : Finset V} {u v x y : V}

variable {A B C W : Finset V} {t : ℕ} {D : V → V → Prop}

omit [Fintype V] in
theorem Band.prepend (p : Band R t A W B) (u : t ≤ C.card) (d : Disjoint C W)
    (s : Spread R C A) : Band R t C (C ∪ W) B := by
  induction p with
  | base a => exact (Band.base u).add d a s
  | @add W E B p v b e ih =>
    rw [← union_assoc]
    obtain ⟨l,r⟩ := disjoint_union_right.mp d
    exact (ih l).add (disjoint_union_left.mpr ⟨r,v⟩) b e

def Routable (R : V → V → Prop) (Q X : Finset V) := ∃ Y, Y ⊆ Q ∧ Link R X Y

theorem Routable.start (R : V → V → Prop) (Q : Finset V) : Routable R Q ∅ :=
  ⟨∅,empty_subset _,empty _⟩

def denied (R : V → V → Prop) (Q X : Finset V) (x : V) :=
  x ∈ X ∨ ¬ Routable R Q (insert x X)

/-- Previously chosen sources are charged to the same separator as the
failed extensions. There is no charge for the set of exits itself. -/
theorem Band.denials (p : Band R t A W B) (ht : 0 < t)
    (sub : ∀ ⦃x y⦄, port R A W B x y → D x y) (b : B ⊆ Q)
    (m : Routable D Q X) : Loss A (A.filter (denied D Q X)) t X.card := by
  obtain ⟨Y,u,l⟩ := m
  obtain ⟨S,Z,r⟩ := l.barrier (A.filter (denied D Q X)) Q (by
    intro x hx e y hy _ a
    exact ((mem_filter.mp hx).2.resolve_left e) ⟨_,insert_subset hy u,a⟩)
  have s : Barrier (port R A W B) (A.filter (denied D Q X)) Q X.card S Z :=
    ⟨r.size,r.entry,fun _ x _ f => r.step x (sub f),r.exit⟩
  simpa only [zero_add] using p.loss (k := 0) ht (filter_subset _ _) s
    (by simp [Loss,sdiff_eq_empty_iff_subset.mpr b])

theorem Band.full (p : Band R t A W B) (ht : 0 < t) :
    ∃ X, X ⊆ A ∧ X.card = t ∧ Routable (port R A W B) B X := by
  let F := port R A W B
  suffices q : ∀ k ≤ t, ∃ X, X ⊆ A ∧ X.card = k ∧ Routable F B X from q t le_rfl
  intro k l
  induction k with
  | zero => exact ⟨∅,empty_subset _,rfl,Routable.start _ _⟩
  | succ k ih =>
    obtain ⟨X,u,v,m⟩ := ih (by omega)
    have a := p.denials ht (fun _ _ r => r) Subset.rfl m
    have z : (A.filter (denied F B X)).card < A.card := by
      by_contra! h
      have s := (Nat.mul_le_mul_right t h).trans a
      rw [v,Nat.mul_comm A.card] at s
      exact (Nat.not_succ_le_self _) (l.trans (Nat.le_of_mul_le_mul_right s (ht.trans_le p.initial.2)))
    obtain ⟨x,h,w⟩ := exists_mem_notMem_of_card_lt_card z
    have q : ¬denied F B X x := fun b => w (mem_filter.mpr ⟨h,b⟩)
    exact ⟨_,insert_subset h u,by rw [card_insert_of_notMem (fun b => q (.inl b)),v],
      Classical.byContradiction fun b => q (.inr b)⟩

end GIE.Flow
