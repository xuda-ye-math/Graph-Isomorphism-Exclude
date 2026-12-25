module

public import Isomorphism.LogSquared.CoordinateRAM.PointAccept

@[expose] public section

/-! # Assemble the ordered positions by scanning the active slots -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape
variable {z : α → Input}

abbrev Input.At (u : Input) := Fin u.slots.length
abbrev Input.slot (u : Input) (j : u.At) := u.slots.get j
abbrev Input.flag (u : Input) (j : u.At) :=
  refineSlot u.C (u.O.embed (u.O.kind (u.slot j))) = true

structure Selection (Γ : Formula.Context α) (z : α → Input) : Prop where
  count : Num Γ (fun i => (z i).slots.length)
  compresses : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (z (e i)).At, Num Δ (fun i => (j i).val) →
    Num Δ (fun i => bit (compress (z (e i)).C ((z (e i)).slot (j i))))
  large : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (z (e i)).At, Num Δ (fun i => (j i).val) →
    Num Δ (fun i => bit ((z (e i)).R.large ((z (e i)).slot (j i))))
  refineAt : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (z (e i)).At, Num Δ (fun i => (j i).val) →
    (∀ i, ¬compress (z (e i)).C ((z (e i)).slot (j i))) →
    Num Δ (fun i => bit ((z (e i)).flag (j i)))
  colors : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (z (e i)).At, Num Δ (fun i => (j i).val) →
    ∀ h : ∀ i, (z (e i)).R.large ((z (e i)).slot (j i)),
    let a := fun i => (⟨(z (e i)).slot (j i),h i⟩ : (z (e i)).R.Big)
    Num Δ (fun i => (z (e i)).width (a i)) ∧
      ∀ k, Num (Δ.bindFin fun i => (z (e i)).width (a i))
        (fun r => bit (r.2 ∈ (z (e r.1)).R.labels (a r.1) k))

namespace Selection
variable (h : Selection Γ z)
include h

theorem blockList : Blocks Γ z := by
  let n := fun i => (z i).slots.length
  let Δ := Γ.bindFin n
  let B := Σ i, Fin (n i)
  let P := fun j : B => compress (z j.1).C ((z j.1).slot j.2)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have index := Num.finIndex Γ n
  apply blocks h.count
  apply cases_word (P := P) (h.compresses inc Sigma.snd index)
  · apply Word.congr ((bit_not (h.large inc Sigma.snd index)).reindex (@Subtype.val B P))
    intro i
    dsimp only
    rw [block_flag,ite_eq_left i.property]
    rfl
  let f := @Subtype.val B (fun i => ¬P i)
  have b := h.refineAt (Δ := Δ.reindex f) (e := fun i => (f i).1)
    ⟨some,fun _ _ => rfl⟩ (fun i => (f i).2) (index.reindex f) (fun i => i.property)
  apply Word.congr (bit_not b)
  intro i
  dsimp only
  rw [block_flag,ite_eq_right i.property]

theorem letterList : Letters Γ z := by
  let n := fun i => (z i).slots.length
  let Δ := Γ.bindFin n
  let B := Σ i, Fin (n i)
  let P := fun j : B => (z j.1).R.large ((z j.1).slot j.2)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have index := Num.finIndex Γ n
  apply letters h.count
  apply band (z := fun i : B => z i.1) (fun j => (z j.1).slot j.2)
    (h.large inc Sigma.snd index)
  let f := @Subtype.val B P
  let a := fun i : Subtype P =>
    (⟨(z (f i).1).slot (f i).2,i.property⟩ : (z (f i).1).R.Big)
  obtain ⟨hn,seen⟩ := h.colors (Δ := Δ.reindex f) (e := fun i => (f i).1)
    ⟨some,fun _ _ => rfl⟩ (fun i => (f i).2) (index.reindex f) (fun i => i.property)
  apply fromColumns (z := fun i => z (f i).1) a _ hn seen
  apply (index.reindex f).congr
  intro i
  exact congrArg Fin.val (activeId_get (C := (z (f i).1).C) (f i).2).symm

theorem positions : Positions Γ z := join h.blockList h.letterList

end Selection
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
