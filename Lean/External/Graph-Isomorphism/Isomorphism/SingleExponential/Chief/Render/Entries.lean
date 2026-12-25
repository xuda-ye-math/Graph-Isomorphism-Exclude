module

public import Isomorphism.SingleExponential.Chief.Render.Marked
public import Isomorphism.First.Enumeration.Mixed.Roster.Values

@[expose] public section

/-!
# Detecting and comparing the tokens of a small slot
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r) (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val)) (g : ∀ i, (z i).C.slotFix (a i).val)
    (hg : Scan.Table Γ (fun i => (z i).u (g i).val))
include h ha hg

theorem reads :
    Num Γ (fun i => bit ((((z i).atom (r i)).smallToken (a i) (g i)).isSome = true)) := by
  let P := fun i => (z i).C.needsLetters (a i).val
  apply cases_word (h.letters _ ha)
  · let e := @Subtype.val α P
    let inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    let hl := fun i : Subtype P => i.property
    let v := fun i : Subtype P => (a (e i)).val
    let f := fun i : Subtype P =>
      ((z (e i)).C.letterPerm (v i) (z (e i)).main (hl i)).rangeRestrict (g (e i))
    have b := h.table inc v (ha.weaken inc) hl
    have m := (h.weaken inc).natural v (ha.weaken inc) hl (fun i => g (e i)) (hg.reindex e)
    apply (b.definedAt (J := fun i => ((z (e i)).atom (r (e i))).ambient (v i) (hl i)) f m).ones.congr
    intro i
    dsimp only
    rw [Frame.Chief.AtomRow.smallToken_isSome _ _ _ i.property]
    rfl
  apply (Num.const _ 1).ones.congr
  intro i
  exact congrArg ones (bit_true (((z i.val).atom (r i.val)).smallToken_plain_isSome
    (a i.val) (g i.val) i.property)).symm

variable (k : ∀ i, (z i).C.slotFix (a i).val)
    (hk : Scan.Table Γ (fun i => (z i).u (k i).val))
include hk

theorem readsSame :
    Num Γ (fun i => bit (((z i).atom (r i)).smallToken (a i) (g i) =
      ((z i).atom (r i)).smallToken (a i) (k i))) := by
  let P := fun i => (z i).C.needsLetters (a i).val
  apply cases_word (h.letters _ ha)
  · let e := @Subtype.val α P
    let inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    let hl := fun i : Subtype P => i.property
    let v := fun i : Subtype P => (a (e i)).val
    let f := fun i : Subtype P =>
      ((z (e i)).C.letterPerm (v i) (z (e i)).main (hl i)).rangeRestrict
    have b := h.table inc v (ha.weaken inc) hl
    have u := (h.weaken inc).natural v (ha.weaken inc) hl (fun i => g (e i)) (hg.reindex e)
    have w := (h.weaken inc).natural v (ha.weaken inc) hl (fun i => k (e i)) (hk.reindex e)
    have q := b.equalityAt (J := fun i => ((z (e i)).atom (r (e i))).ambient (v i) (hl i))
      (fun i => f i (g (e i))) (fun i => f i (k (e i))) u w
    exact q.ones.congr fun i => congrArg ones (congrArg bit (propext
      (((z (e i)).atom (r (e i))).smallToken_same _ _ _ (hl i)).symm))
  let e := @Subtype.val α (fun i => ¬ P i)
  let inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have hn := h.shown.data.degree
  have hm : Scan.Table Γ (fun i => (z i).u ((g i).val * (k i).val⁻¹)) := by
    apply Word.congr (hg.mul (hk.inv hn) hn)
    intro i
    simp only [map_mul,map_inv]
  have w := (h.weaken inc).shown.layers.activeKernel (fun i => (a (e i)).val)
    (ha.weaken inc) (fun i => g (e i) * (k (e i))⁻¹) (hm.reindex e)
  exact w.ones.congr fun i => congrArg ones (congrArg bit (propext
    (((z (e i)).atom (r (e i))).plain_equal _ i.property _ _)))

omit hg hk
theorem readable :
    FirstToken.Visible Γ (fun i => ((z i).atom (r i)).shortCatalog (a i))
      (fun i g => (z i).u g.val) where
  degree := h.shown.data.degree
  list := h.shortWords a ha
  valid {_} {_} {e} inc := (h.weaken inc).reads (fun i => a (e i)) (ha.weaken inc)
  same {_} {_} {e} inc := (h.weaken inc).readsSame (fun i => a (e i)) (ha.weaken inc)

theorem items :
    Coded Γ (fun i => (((z i).atom (r i)).shortCatalog (a i)).key)
      (fun i => ((z i).atom (r i)).shortItems (a i)) :=
  (h.readable a ha).items (fun i => (((z i).atom (r i)).smallGroup (a i)).dec)
    (fun i => ((z i).atom (r i)).shortRoster (a i))
    (fun _ => rfl)

theorem readSlot (x : ∀ i, ((z i).atom (r i)).SlotValue (a i))
    (g : ∀ i, (z i).C.slotFix (a i).val)
    (hg : Scan.Table Γ (fun i => (z i).u (g i).val))
    (ok : ∀ i, ((z i).atom (r i)).smallToken (a i) (g i) = some (x i)) :
    Spectral.At Γ (fun i => ((z i).atom (r i)).shortItems (a i)) x :=
  (h.readable a ha).read _ (h.items a ha)
    (fun i => ((z i).atom (r i)).shortItems_distinct (a i))
    (fun i => ((z i).atom (r i)).shortItems_full (a i)) x g hg ok

theorem preimage (x : ∀ i, ((z i).atom (r i)).SlotValue (a i))
    (hx : Spectral.At Γ (fun i => ((z i).atom (r i)).shortItems (a i)) x) :
    Scan.Table Γ (fun i => (z i).u (((z i).atom (r i)).shortPreimage (a i) (x i)).val) :=
  (h.readable a ha).recover _ (h.items a ha) x hx

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
