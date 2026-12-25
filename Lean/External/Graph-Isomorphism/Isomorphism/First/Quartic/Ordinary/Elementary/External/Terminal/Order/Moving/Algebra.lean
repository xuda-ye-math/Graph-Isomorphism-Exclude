module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Keys
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Lift
public import GIMachine.Quartic.Affine.Scalars.Implementation

@[expose] public section

/-!
# An ordered prime-field basis of one active matrix algebra

The full chief layer gives a relative centralizer. The kernel of a
simple projection singles out the required commuting matrix algebra
inside it. Its rank also determines the dimension of the moving slot.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)


private theorem read_square {k n : α → ℕ} (hk : Num Γ k) (pos : ∀ i, 0 < k i)
    (hs : Num Γ (fun i => k i * n i ^ 2)) : Num Γ n := by
  let l := fun i => k i * n i ^ 2 + 1
  let f := fun i (z : Fin (l i)) => if k i * (z.val*z.val) = k i * n i ^ 2 then z.val else 0
  have hi := Num.finIndex Γ l
  have hl := hs.add (Num.const _ 1)
  have hw := Num.iteEq ((hk.liftFin l).mul (hi.mul hi)) (hs.liftFin l) hi (Num.const _ 0)
  apply (Num.sumFin hl (f := f) hw).congr
  intro i
  have he : n i < l i := Nat.lt_succ_of_le
    ((show n i ≤ n i ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_left _ (pos i)))
  let z : Fin (l i) := ⟨n i,he⟩
  rw [Finset.sum_eq_single z]
  · simp [f,z,sq]
  · intro y _ hy
    have hn : k i * (y.val*y.val) ≠ k i * n i ^ 2 := by
      intro e
      have hh := Nat.eq_of_mul_eq_mul_left (pos i) e
      apply hy
      apply Fin.ext
      change y.val = n i
      nlinarith
    exact ite_eq_right hn
  · simp

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

include h ha

theorem activeAlgebra : Word Γ (fun i =>
    Elimination.rows (M i).coords.endomorphisms.tests ((C i).activeAlgebra (a i))) := by
  let j := fun i => ((C i).activeRead.symm (a i)).1
  let k := fun i => ((C i).activeRead.symm (a i)).2
  obtain ⟨hj,hk⟩ := h.activeCells a ha
  have hs := h.data.slotRows h.view C (fun i => (j i).val)
    (h.survey.level (fun i => (j i).val.castSucc) hj)
    (h.survey.level (fun i => (j i).val.succ) (hj.add (Num.const _ 1)))
  have ht := h.data.layerRows h.view (fun i => (C i).activeDenominator (j i) (k i))
    (h.activeDenominator j hj k hk)
  exact h.data.endCentral _ _ hs ht

theorem activeDegree : Num Γ (fun i => (C i).activeDegree (a i)) := by
  have hn := Elimination.rank (p := p) (V := fun i => Module.End (ZMod (p i)) (M i).V)
    (fun i => (M i).coords.endomorphisms.tests) (fun i => (C i).activeAlgebra (a i))
    h.data.prime h.data.endWidth (h.activeAlgebra a ha)
  apply read_square (h.data.scalarBasis C).size ?_
  · apply hn.congr
    intro i
    rw [(M i).coords.endomorphisms.echelon_dimension,(C i).activeAlgebra_rank]
  · intro i
    have hp := Module.finrank_pos (R := ZMod (p i)) (M := (M i).powerBase.K)
    rw [Module.finrank_eq_card_basis (C i).scalarBasis,Fintype.card_fin] at hp
    exact hp

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

