module

public import Isomorphism.SingleExponential.Chief.Render.Slots
public import Isomorphism.SingleExponential.Chief.Plain
public import Isomorphism.First.Enumeration.Mixed.Atoms.Symbol

@[expose] public section

/-!
# Testing the retained-letter kernel and listing its right cosets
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

open GI.Position.Batches GI.RAM.First.Affine.Chart

private theorem fixes_bit {n : α → ℕ} {B : ∀ i, Fin 4 → Finset (Fin (n i))}
    (t : Atoms.Table Γ B) {f : ∀ i, Equiv.Perm (Fin (n i))} (hf : Scan.Table Γ f) :
    Num Γ (fun i => bit ((f i).sign = 1 ∧ ∀ x ∈ letters (B i), f i x = x)) := by
  have x := Num.finIndex Γ n
  have u := (hf.liftFin n).apply (j := Sigma.snd) x
  exact bit_and (Atoms.positive t.size hf) (bit_forall t.size
    (Atoms.impliesBit ((t.liftFin n).nonzero Sigma.snd x)
      ((bit_eq_num u x).congr fun _ => by rw [Fin.val_inj])))

namespace Parsed

variable (h : Parsed Γ z r) (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val)) (hl : ∀ i, (z i).C.needsLetters (a i).val)

include h ha

theorem markedMatches : Seed.Matches Γ
    (fun i => cosets (((z i).atom (r i)).marked (a i) (hl i)))
    (fun _ => QuotientGroup.mk 1)
    (fun i => (z i).u.comp ((z i).C.slotFix (a i).val).subtype) := by
  intro β Δ e k hk g j hg hj
  let inc : Inclusion Γ Δ e := ⟨k,hk⟩
  have H := h.weaken inc
  let u := fun i => (z (e i)).u
  have hm : Scan.Table Δ (fun i => u i ((g i).val * (j i).val⁻¹)) := by
    have hg' : Scan.Table Δ (fun i => u i (g i).val) := hg
    have hj' : Scan.Table Δ (fun i => u i (j i).val) := hj
    apply Word.congr (hg'.mul (hj'.inv H.shown.data.degree) H.shown.data.degree)
    intro i
    simp only [map_mul,map_inv]
  let valid := fun i => hl (e i)
  have t := h.table inc _ (ha.weaken inc) valid
  have f := H.natural _ (ha.weaken inc) valid (fun i => g i * (j i)⁻¹) hm
  apply (fixes_bit t f).congr
  exact fun i => congrArg bit (propext (cosets_iff
    (((z (e i)).atom (r (e i))).marked (a (e i)) (hl (e i))) (g i) (j i)).symm)

theorem markedWords :
    PermList Γ (fun i => (((z i).atom (r i)).markedWords (a i) (hl i)).map
      (fun g => (z i).u g.val)) := by
  let t := fun i => (z i).atom (r i)
  have b := (Num.const Γ 2).mul (adaptive_request h.shown.degree h.shown.scale
    h.shown.data.dimension (fun i => (z i).M.dimension_pos_iff.mpr inferInstance) (fun i => (z i).hd))
  exact Solvable.Selection.tails_word (fun i => (t i).marked (a i) (hl i))
    (fun i => (z i).u.comp ((z i).C.slotFix (a i).val).subtype)
    (fun i => (z i).C.activeGenerators (a i).val) (fun i => (t i).markedTest (a i) (hl i))
    (fun i => (t i).markedTest_spec (a i) (hl i)) h.shown.data.degree b
    (h.shown.layers.activeGens _ ha) (fun i => (t i).marked_bound (a i) (hl i))
    (h.markedMatches a ha hl)

theorem shortWords :
    PermList Γ (fun i => (((z i).atom (r i)).shortWords (a i)).map
      (fun g => (z i).u g.val)) := by
  let P := fun i => (z i).C.needsLetters (a i).val
  apply cases_word (h.letters _ ha)
  · let e := @Subtype.val α P
    let inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have m := (h.weaken inc).markedWords (fun i => a (e i)) (ha.weaken inc) (fun i => i.property)
    apply Word.congr m
    intro i
    dsimp only
    rw [Frame.Chief.AtomRow.shortWords_marked _ _ i.property]
  let e := @Subtype.val α (fun i => ¬ P i)
  let inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have H := (h.weaken inc).shown
  have m := H.layers.plainWords _ (ha.weaken inc) (fun i => (z (e i)).hd) H.scale
    (fun i => (z (e i)).main) (fun i => i.property)
  apply Word.congr m
  intro i
  dsimp only
  rw [Frame.Chief.AtomRow.shortWords_plain _ _ i.property]
  rfl

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
