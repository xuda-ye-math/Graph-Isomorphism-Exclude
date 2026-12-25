module

public import Isomorphism.LogSquared.AlphabetRAM.Roster

@[expose] public section

/-! # Compiling a finite collection of bit tests into a single program -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


namespace Fixed
open GI.LogSquared.Alphabet.Elements

variable {α β ι : Type} {Γ : Context α}

def Known (Γ : Context α) (f : α → β) : Prop :=
  ∀ b, Num Γ (fun i => bit (f i = b))

theorem number {s : ℕ} {f : α → Fin s} (h : Num Γ (fun i => (f i).val)) :
    Known Γ f := by
  intro v
  apply (h.iteEq (Num.const _ v.val) (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  simp [Fin.val_inj,bit]

theorem all [Finite ι] (p : α → ι → Prop)
    (h : ∀ j, Num Γ (fun i => bit (p i j))) :
    Num Γ (fun i => bit (∀ j, p i j)) := by
  have scan (l : List ι) : Num Γ (fun i => bit (∀ j ∈ l, p i j)) := by
    induction l with
    | nil => exact (Num.const _ 1).congr (by simp [bit])
    | cons j l ih =>
      apply (bit_and (h j) ih).congr
      intro i
      simp
  let := Fintype.ofFinite ι
  exact (scan Finset.univ.toList).congr (by simp)

theorem function [Finite ι] {f : α → ι → β} (h : ∀ j, Known Γ (fun i => f i j)) :
    Known Γ f := by
  intro v
  apply (all (fun i j => f i j = v j) (fun j => h j (v j))).congr
  intro i
  exact congrArg bit (propext funext_iff.symm)

theorem join {f : α → β} {g : α → ι} (h : Known Γ f) (k : Known Γ g) :
    Known Γ (fun i => (f i, g i)) := by
  rintro ⟨u,v⟩
  apply (bit_and (h u) (k v)).congr
  intro i
  simp

/-- The finite type is fixed before the RAM program is chosen. The search
through its values has an absolute cost, independent of the cover degree. -/
theorem output [Finite β] {f : α → β} (h : Known Γ f) {w : α → Bits}
    (hw : ∀ i j, f i = f j → w i = w j) : Word Γ w := by
  let g := fun b => if e : ∃ i, f i = b then w e.choose else []
  have hg (i : α) : g (f i) = w i := by
    have e : ∃ j, f j = f i := ⟨i,rfl⟩
    rw [show g (f i) = _ from dite_eq_left e]
    exact hw _ _ e.choose_spec
  let find := fun l : List β => fun i => if f i ∈ l then g (f i) else []
  have scan (l : List β) : Word Γ (find l) := by
    induction l with
    | nil => exact (Word.const _ []).congr (by simp [find])
    | cons b l ih =>
      apply (Word.iteEq (h b) (Num.const _ 1) (Word.const _ (g b)) ih).congr
      intro i
      by_cases e : f i = b <;> simp [find,bit,e]
  let := Fintype.ofFinite β
  exact (scan Finset.univ.toList).congr (by simp [find,hg])

end Fixed

end GI.LogSquared.Alphabet
end
