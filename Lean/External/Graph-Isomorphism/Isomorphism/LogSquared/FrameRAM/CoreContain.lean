module

public import Isomorphism.LogSquared.FrameRAM.CoreProgram

@[expose] public section

/-! # The computed normal subgroup contains every small-movement perfect subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open Subgroup Support
variable (v : Node) (J : Subgroup v.H) (l : List v.v.P.I) (k : ℕ)
    (hk : k = 4*v.z.t) (full : ∀ x, x ∈ l) (L : Subgroup J) (hl : v.nucleus J ≤ L)

include hk full hl in
theorem belowPieces :
    v.nucleus J ≤ ⨆ j, supported (v.projection J) (v.symbols J) (atRow l k j) ⊓ L.normalCore := by
  classical
  have hcore : v.nucleus J ≤ L.normalCore := normal_le_normalCore.mpr hl
  apply (Passive.join_le _ _ _).mpr
  intro P hp he
  have _ := he.1
  let A := v.names J
  let B := A.support P
  have hb : B.card ≤ k := ((A.support_le P).trans he.2).trans_eq hk.symm
  obtain ⟨j,hj⟩ := Support.complete l full B hb
  refine le_iSup_of_le j (le_inf ?_ ((Passive.contains _ _ _ _ hp he).trans hcore))
  rw [hj]
  intro g hg
  apply (supported_iff _ _ _ _).mpr
  refine ⟨hp hg,fun i hi => ?_⟩
  exact inactive A _ _ (v.sees J) i (fun ha =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)) hg

end Node

end GI.LogSquared.FrameRAM
end
