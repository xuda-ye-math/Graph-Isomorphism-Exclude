module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutTests
public import Isomorphism.LogSquared.CoordinateRAM.PointCompare

@[expose] public section

/-! # Read the kernel condition without factorizing a batch element -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

open GI.Position.Equalizer GI.Position.Batches GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.First.Quartic.LabelScheme GI.RAM.QuarticProjection
open GI.RAM.First.Affine.Chart
attribute [local instance] pointType ambientEq
namespace CutRow
variable {b : α → CutRow}

theorem Colors.pull (c : Colors Γ x) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Colors Δ (fun i => x (e i)) where
  marked {_} {_} {f} j := c.marked (e := e ∘ f)
    ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  same {_} {_} {f} j := c.same (e := e ∘ f)
    ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩

def signal (v : CutRow) (g : v.stab) (k : v.a.Place) :=
  Equiv.Perm.sign (v.masked k g) = 1 ∧
  (v.atPlace k ∉ v.field → (v.rest k).card < 5 → (v.turnAt g k).val = k.val)

namespace Display
variable (h : Display Γ b) (c : Colors Γ (fun i => (b i).a))
    (k : ∀ i, (b i).a.Place) (hk : Num Γ (fun i => (k i).val))
    (g : ∀ i, (b i).stab) (hg : Scan.Table Γ (fun i => (b i).turnAt (g i)))

include h c hk hg

theorem signalBit (hl : ∀ i, (b i).letter (k i)) :
    Num Γ (fun i => bit ((b i).signal (g i) (k i))) := by
  have pos := Atoms.positive h.names.toLengths.places (h.maskTable c k hk hl g hg)
  have large := Selector.leBit (Num.const Γ 5) (h.countRest c k hk hl)
  have eq := bit_eq_num (hg.apply (j := k) hk) hk
  have out := bit_not (h.fieldBit k hk)
  apply (bit_and pos (bit_not (bit_and out (bit_and (bit_not large) (bit_not eq))))).congr
  intro i
  exact congrArg bit (propext (by simp only [signal,not_and,not_le,not_not]))

theorem testBit :
    Num Γ (fun i => bit ((b i).testPlace (g i) (k i))) := by
  let P : α → Prop := fun i => (b i).letter (k i)
  let e := @Subtype.val α P
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have l : Num Γ (fun i => bit (P i)) :=
    c.marked (e := id) ⟨id,fun _ _ => rfl⟩ k hk
  have t := (h.pull inc).signalBit (c.pull inc) (fun z => k (e z)) (hk.weaken inc)
    (fun z => g (e z)) (Word.weaken hg inc) (fun z => z.property)
  apply (bit_not (PointBoard.guarded (P := P) (Q := fun i => ¬(b i).signal (g i) (k i))
    l (bit_not t))).congr
  intro i
  exact congrArg bit (propext (by rw [not_and,not_not]; rfl))

end Display

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
