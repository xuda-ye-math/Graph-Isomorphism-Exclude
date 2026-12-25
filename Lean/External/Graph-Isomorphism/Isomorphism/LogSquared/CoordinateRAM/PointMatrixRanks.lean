module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixRow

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
theorem chart_ranked {T : Type} [Group T] {w : ℕ} (L : LinearChart T w)
    (g : L.G) (v : L.I → L.F) (t : Bool) :
    chartTest L (Roster.rank L.elements g) (Roster.rank L.vectors v) t ↔
      Letters.fixes L t g v := by
  unfold chartTest ModelPlay.ranked
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    have e : i = Roster.position L.elements g := Fin.ext hi
    have f : j = Roster.position L.vectors v := Fin.ext hj
    rw [e,f,Roster.retrieve,Roster.retrieve] at h
    exact h
  · intro h
    refine ⟨Roster.position L.elements g,rfl,Roster.position L.vectors v,rfl,?_⟩
    rw [Roster.retrieve,Roster.retrieve]
    exact h

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
