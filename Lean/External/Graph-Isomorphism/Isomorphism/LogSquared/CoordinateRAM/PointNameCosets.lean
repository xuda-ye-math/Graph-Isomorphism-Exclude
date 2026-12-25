module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameRead
public import GIReduce.LogSquared.Positions.ChartRoster
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-! # Recognize cosets by comparing the actions on all heavy names -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.RAM.First.Affine.Chart

variable (a : PointBoard)

abbrev fixedGroup := naming a.D a.upper.subtype

theorem naming_iff (g : a.upper) : a.fixedPositions g ↔ g ∈ a.fixedGroup := by
  rw [a.fixes_iff,← nameTest_iff a.D a.upper.subtype g,nameTest,decide_eq_true_eq]
  rfl

theorem Names.matches (h : Names Γ x) :
    Seed.Matches Γ (fun i => cosets (x i).fixedGroup)
      (fun _ => QuotientGroup.mk 1) (fun i => (x i).faithfulAction) := by
  intro β Δ e r he g z hg hz
  have p := h.pull (Δ := Δ) (e := e) ⟨r,he⟩
  have hn := p.total
  have wt : Scan.Table Δ (fun i => (x (e i)).faithfulAction (g i * (z i)⁻¹)) :=
    Word.congr (hg.mul (hz.inv hn) hn) fun i => by
      let f := (x (e i)).faithfulAction
      exact congrArg (Codec.permutation _).put ((map_mul f (g i) (z i)⁻¹).trans
        (congrArg (fun a => f (g i) * a) (map_inv f (z i)))).symm
  apply (p.fixed (fun i => g i * (z i)⁻¹) wt).congr
  intro i
  exact congrArg bit (propext (((x (e i)).naming_iff _).trans
    (cosets_iff (x (e i)).fixedGroup (g i) (z i)).symm))

theorem upper_finite : Finite a.upper :=
  Finite.of_injective a.faithfulAction a.upper_injective

abbrev costNames := 2 ^ LinearLayout.mass a.A a.w

abbrev representatives := nameReps a.D a.upper.subtype a.sources
abbrev stabilizers := nameGenerators a.D a.upper.subtype a.sources

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
