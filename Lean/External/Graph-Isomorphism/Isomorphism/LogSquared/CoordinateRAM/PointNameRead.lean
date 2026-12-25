module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameTest

@[expose] public section

/-! # Compute the heavy stabilizer test on the original list of points -/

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

open GI.RAM.First.Quartic.LabelScheme

structure Names (Γ : Formula.Context α) (x : α → PointBoard) : Prop extends Lengths Γ x where
  heavy : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ k : ∀ i, (x (e i)).Site, Num Δ (fun i => (k i).val) →
      Num Δ (fun i => bit ((x (e i)).isHeavy (k i)))

namespace Names

theorem pull (h : Names Γ x) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Names Δ (fun i => x (e i)) where
  toLengths := h.toLengths.pull inc
  heavy {_} {_} {f} j := h.heavy (e := e ∘ f)
    ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩

theorem fixed (h : Names Γ x) (g : ∀ i, (x i).upper)
    (hg : Scan.Table Γ (fun i => (x i).faithfulAction (g i))) :
    Num Γ (fun i => bit ((x i).fixedPositions (g i))) := by
  let n := fun i => (x i).points.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := h.toLengths.pull inc
  have src := (t.locate Sigma.snd (Num.finIndex Γ n)).site
  have dst := (t.locate (fun z => ((x z.1).faithfulAction (g z.1))⁻¹ z.2)
    (((hg.inv h.total).liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n))).site
  have tag := h.heavy inc (fun z => (x z.1).positionOf z.2) src
  unfold fixedPositions
  apply bit_forall h.total
  apply (bit_not (bit_and tag (bit_not (bit_eq_num dst src)))).congr
  intro z
  exact congrArg bit (propext (by simp only [not_and,not_not,positionOf]))

end Names

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
