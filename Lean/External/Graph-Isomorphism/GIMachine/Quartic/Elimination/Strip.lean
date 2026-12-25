module

public import GIMachine.Quartic.Elimination.Step
public import GIReduce.Algebra.Finite.Quotient

@[expose] public section

/-!
# Applying the pivot projections to a separate argument

A vector being reduced must never serve as a pivot. It receives the
same projections as the active rows but is kept outside the search.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (cs : List (V →ₗ[ZMod p] ZMod p)) (xs : List V) (v : V)

theorem reduce_snoc (c : V →ₗ[ZMod p] ZMod p) :
    FiniteAlgebra.reduceRows xs (cs ++ [c]) v =
      stripPivot c (retained cs xs) (FiniteAlgebra.reduceRows xs cs v) := by
  induction cs generalizing xs v with
  | nil => rfl
  | cons b cs ih => exact ih (projectRows b xs) (stripPivot b xs v)

def stripState := First.Labels.pair (rows cs xs) (row cs v)

def stripStage (k : ℕ) :=
  stripState cs (retained (cs.take k) xs) (FiniteAlgebra.reduceRows xs (cs.take k) v)

def stripNext (c : V →ₗ[ZMod p] ZMod p) :=
  stripState cs (projectRows c xs) (stripPivot c xs v)

theorem strip_step (j : Fin cs.length) :
    stripStage cs xs v (j.val+1) =
      stripNext cs (retained (cs.take j.val) xs)
        (FiniteAlgebra.reduceRows xs (cs.take j.val) v) (cs.get j) := by
  rw [stripStage,List.take_succ_eq_append_getElem j.isLt,retained_snoc,reduce_snoc]
  rfl

def stripBound (p n m : ℕ) := 2 * capacity p n m + 1 + (m + 1 + m * p)

theorem strip_bound (k : ℕ) :
    (stripStage cs xs v k).length ≤ stripBound p xs.length cs.length := by
  have hx := rows_length cs (retained (cs.take k) xs)
  rw [retained_length] at hx
  rw [stripStage,stripState,First.Labels.pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _)
    (Coeff.vector_length cs (fun f => f (FiniteAlgebra.reduceRows xs (cs.take k) v)))

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {cs ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))} {xs ys : ∀ a, List (V a)} {v : ∀ a, V a}

theorem strip_hit (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    (hx : Word Γ (fun a => rows (cs a) (xs a))) (hv : Word Γ (fun a => row (cs a) (v a)))
    {j : ∀ a, Fin (cs a).length} (hj : Num Γ (fun a => (j a).val))
    {i : ∀ a, Fin (xs a).length} (hi : Num Γ (fun a => (i a).val))
    (he : ∀ a, pivot (xs a) ((cs a).get (j a)) = some ((xs a).get (i a))) :
    Word Γ (fun a => stripNext (cs a) (xs a) (v a) ((cs a).get (j a))) := by
  have table := project hp hc hc hx hx (j := j) (i := i) hj hi he
  have k := entry hc hx (i := i) (j := j) hi hj
  have base := scale_row hp (k.inv hp) (row_at hc hx (i := i) hi)
  have shift := scale_row hp (value_at hv (j := j) hj) base
  apply (First.Labels.writePair table (sub_row hp hv shift)).congr
  intro a
  have eq := he a
  unfold pivot at eq
  rw [stripNext,stripPivot,eq]
  rfl

theorem strip (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    {j : ∀ a, Fin (cs a).length} (hj : Num Γ (fun a => (j a).val))
    (hw : Word Γ (fun a => stripState (cs a) (xs a) (v a))) :
    Word Γ (fun a => stripNext (cs a) (xs a) (v a) ((cs a).get (j a))) := by
  obtain ⟨hx,hv⟩ := First.Labels.readPair hw
  let f := fun a => (cs a).get (j a)
  apply by_pivot (xs := xs) f (count hx) (column hc hx (j := j) hj)
  · intro β e he
    apply (hw.reindex e).congr
    intro b
    have eq := he b
    unfold pivot f at eq
    rw [stripNext,projectRows,eq,stripPivot,eq]
    rfl
  · intro β e i hi he
    exact strip_hit (Γ := Γ.reindex e) (V := fun b => V (e b)) (p := fun b => p (e b))
      (cs := fun b => cs (e b)) (xs := fun b => xs (e b)) (v := fun b => v (e b))
      (i := i) (j := fun b => j (e b)) (hp.reindex e) (hc.reindex e)
      (hx.reindex e) (hv.reindex e) (hj.reindex e) hi he

end GI.RAM.Quartic.Elimination
