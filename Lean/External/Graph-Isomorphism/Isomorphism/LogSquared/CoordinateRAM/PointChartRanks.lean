module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartRow

@[expose] public section

/-! # The two indexed witnesses describe precisely the given group element and letter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical


open PrefixRead PointBoard
theorem at_position {U : Type} (a : CoverTable U) (u : U) (p : U → Prop) :
    ModelPlay.atRank a.rows (Roster.rank a u) p ↔ p u := by
  constructor
  · rintro ⟨j,h,k⟩
    have e : j = Roster.position a u := Fin.ext h
    rwa [e,Roster.retrieve] at k
  intro h
  exact ⟨Roster.position a u,rfl,by rwa [Roster.retrieve]⟩

theorem chart_op_ranked {T : Type} [Group T] {w : ℕ} (L : LinearChart T w)
    (g : L.G) (v x y : L.I → L.F) (t : ModelPlay.Question) :
    chartActions L (Roster.rank L.elements g) (Roster.rank L.vectors v)
      (Roster.rank L.vectors x) (Roster.rank L.vectors y) t ↔
      ModelPlay.actionTest (L.matrix g).val v x y t := by
  unfold chartActions ModelPlay.indexed
  rw [at_position,at_position,at_position,at_position]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
