module

public import Isomorphism.LogSquared.ModuleRAM.Inside

@[expose] public section

/-! # Recovering the matrices on a proper submodule from the ambient matrices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ModuleTest

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open scoped _root_.Classical

namespace Action
open GI.RAM.First.Quartic.Inflation.Affine.Change

variable {α : Type} {Γ : Context α} (x : α → Action)

theorem read (h : Word Γ (fun i => (x i).input)) :
    Affine.Data Γ (M := fun i => (x i).frame) (fun i => (x i).blank)
      (fun i => Affine.Principal.zeroJob (x i).frame) :=
  Affine.Data.read h

theorem recover (h : Word Γ (fun i => (x i).input)) (c : ∀ i, (x i).frame.Cut)
    (hc : Word Γ (fun i => Elimination.rows (x i).coords.tests (c i).rows)) :
    Word Γ (fun i => ((x i).inside (c i)).input) := by
  have d := read x h
  let z := fun i => (x i).inside (c i)
  let n := fun i => (x i).frame.gens.length
  have im := (d.liftFin n).image (fun i => i.2) (Num.finIndex Γ n)
  have m := from_images d c hc (fun i => (x i).frame.gens) d.count im
  have r : Affine.Data Γ (M := fun i => (z i).frame) (fun i => (z i).blank)
      (fun i => Affine.Principal.zeroJob (z i).frame) := by
    refine ⟨d.prime,d.degree,?_,d.perms,?_,?_,?_,?_⟩
    · exact d.width.congr fun i => ((x i).coords.cut_lengths (c i).rows).2.2.1.symm
    · exact hc.congr fun i => (inside_basis (x i).coords (c i).rows).symm
    · exact d.offsets.congr fun i => ((x i).offsets (c i)).symm
    · exact m.congr fun i => ((x i).lower_tensor (c i)).symm
    exact d.target.congr fun i => ((x i).zero (c i)).symm
  exact r.write

end Action

end GI.LogSquared.ModuleTest
end
