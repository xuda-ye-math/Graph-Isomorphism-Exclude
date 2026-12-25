module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkTable

@[expose] public section
/-! # Relate board tags to the numbered letter product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

namespace PositionTape
namespace Branch

abbrev Actor (u : Branch) : Type := ↥(u.z.R.mixedTable u.z.c u.z.main u.z.O u.D).layout.ambient

variable {b : α → Branch}
    (h : Positions Γ (fun i => (b i).z))
    (g : ∀ i, (b i).Actor)
    (forward : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ s : ∀ i, (b (e i)).z.Row, Spectral.At Δ (fun i => (b (e i)).z.sites) s →
      Spectral.At Δ (fun i => (b (e i)).z.sites) (fun i => (g (e i)).val.outer (s i)))

abbrev projected (u : Branch) (v : u.Actor) : ∀ j, Atoms.Product (u.z.R.labels j) :=
  u.z.R.part u.z.c u.z.main u.z.O u.D (by with_reducible_and_instances exact v)

abbrev restored (u : Branch) (v : u.Actor) (j : u.z.R.Big) :=
  u.z.R.recovered (u.projected v) j

theorem positiveTag (u : Branch) (m : u.z.R.Marked) :
    u.z.tag (.inr m) - 1 = m.2.val.val := rfl

theorem tag_recovered (u : Branch) (j : u.z.R.Big) (x : u.z.Letter j) (m : u.z.R.Marked)
    (hm : u.z.R.letterAt j x = some m) (v : u.Actor) :
    u.z.tag (v.val.outer (.inr m)) - 1 = (u.restored v j x).val := by
  have k := u.z.R.recoveredMark u.z.c u.z.main u.z.O u.D (by with_reducible_and_instances exact v) j x m hm
  have t := u.z.R.forwardMark u.z.c u.z.main u.z.O u.D (by with_reducible_and_instances exact v) m
  refine (congrArg (fun r => u.z.tag r - 1) t).trans ?_
  refine (u.positiveTag _).trans ?_
  with_reducible_and_instances exact k.symm

include h forward in
theorem projectTable (j : ∀ i, (b i).z.R.Big)
    (hj : Spectral.At Γ (fun i => (b i).z.slots) (fun i => (j i).val))
    (hn : Num Γ (fun i => (b i).z.width (j i))) :
    Scan.Table Γ (k := fun i => (b i).z.width (j i))
      (fun i => (b i).restored (g i) (j i)) := by
  exact h.restoredTable (fun i => (b i).projected (g i))
    (fun i => (g i).val.outer) forward j hj hn
    (fun i x m hm => (b i).tag_recovered (j i) x m hm (g i))

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
