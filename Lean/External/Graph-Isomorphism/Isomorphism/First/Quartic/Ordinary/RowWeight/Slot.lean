module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Panel
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Reading local weights and comparing with the maximum

Weights may be exponentially larger than their bit lengths, so the
calculation stays binary. To test an inequality against the maximum it
suffices to test each slot separately. The padding value one is always
strictly below the right-hand side, even if there are no slots.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.Faithful.Ordinary GI.Height.Alignment
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.First.Quartic.LabelScheme (bit_forall)

variable {α : Type} {Γ : Formula.Context α} {j m : α → ℕ}

theorem encoded (hj : Num Γ j) (hm : Num Γ m) :
    Word Γ (fun i => Binary.code (weight (j i) (m i))) := by
  have w := Num.const Γ 1
  have ht : Num Γ (fun i => max 1 (m i)) :=
    (w.iteLe hm hm w).congr fun i => (max_def _ _).symm
  exact Binary.mul (Binary.pow (Binary.ofNum (Num.const _ 2)) hj) (Binary.ofNum ht)

private theorem maximum {I : Type} [Fintype I] (u v : I → ℕ) (j m : ℕ) :
    (∀ i, ¬ 2 * weight j m ^ 32 ≤ weight (u i) (v i) ^ 32) ↔
      maximumWeight u v ^ 32 < 2 * weight j m ^ 32 := by
  let f := fun a : Option I => a.elim 1 fun i => weight (u i) (v i)
  constructor
  · intro h
    obtain ⟨a,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    change (Finset.univ.sup' Finset.univ_nonempty f) ^ 32 < _
    rw [e]
    cases a with
    | none =>
      change (1:ℕ)^32 < _
      rw [one_pow]
      have hp := Nat.pow_pos (weight_pos j m) (n := 32)
      omega
    | some i => exact not_le.mp (h i)
  intro h i
  have hl : weight (u i) (v i) ≤ maximumWeight u v :=
    Finset.le_sup' f (Finset.mem_univ (some i))
  exact not_le.mpr ((Nat.pow_le_pow_left hl _).trans_lt h)

variable {x : α → Layers.Input} (h : Layers.Given Γ x)
    (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)

include h hp

theorem slot (a : ∀ i, Fin (x i).F.m) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => (x i).F.slotWeight (a i)) := by
  obtain ⟨hr,hk⟩ := RowMarks.local_data h hp a ha
  exact total (fun i => view (x i).F) (fun i => (x i).F.roots)
    (fun i => (x i).F.roots_generated) (fun i => (x i).F.weightNode (a i))
    h.size ((shown_iff (fun i => (x i).F) _).mpr hr)
    ((shown_iff (fun i => (x i).F) (fun i => (x i).F.localKernel (a i))).mpr hk)

include o

theorem level (a : ∀ i, Fin (x i).F.m) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((x i).F.filtration (a i)).levels) := by
  obtain ⟨hr,hk⟩ := RowMarks.local_data h hp a ha
  exact (filtration o (fun i => (x i).F) a h.size hr hk).1

theorem marked (hj : Num Γ j) (hm : Num Γ m) :
    Num Γ (fun i => bit (mark (x i).F.integerMax (j i) (m i) = true)) := by
  let n := fun i => (x i).F.m
  have hn : Num Γ n := Layers.Visible.slots h.parts.1
  have hs := RowMarks.lift_given h n
  have hs' := fun a : Σ i, Fin (n i) => hp a.1
  have hi := Num.finIndex Γ n
  have hl := encoded (level hs hs' o Sigma.snd hi) (slot hs hs' Sigma.snd hi)
  have w := Binary.pow (encoded hj hm) (Num.const _ 32)
  have ht := Binary.mul (Binary.ofNum (Num.const _ 2)) w
  have he := bit_not (Binary.le (ht.liftFin n) (Binary.pow hl (Num.const _ 32)))
  have hall := bit_forall (q := fun i a =>
    ¬ 2 * weight (j i) (m i) ^ 32 ≤
        weight ((x i).F.filtration a).levels ((x i).F.slotWeight a) ^ 32) hn he
  apply (bit_and (bit_not (bit_isZero hm)) hall).congr
  intro i
  apply congrArg bit
  apply propext
  rw [mark,decide_eq_true_eq,Frame.integerMax]
  exact and_congr Nat.pos_iff_ne_zero.symm (maximum _ _ _ _)

end GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

