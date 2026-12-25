module

public import Isomorphism.LogSquared.ExplicitRAM.Controller
public import Isomorphism.LogSquared.Feedback.Standalone

@[expose] public section

/-!
# The external explicit-action interface from one compact child

The same program handles intersections, tables and strings, including
negative instances. Its output is a complete preimage on the original
cover. The child implementation remains an explicit premise.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

open GI.LogSquared.Feedback

variable (main : GI.CFSG)

include main in
theorem uniform {k : ℕ} (S : Service (k+1)) : Explicit.Uniform := by
  obtain ⟨P,a,b,run⟩ := standalone (S.block main) (fun i => (S.job i).before_le)
  refine ⟨P,a,b,?_⟩
  intro d m C q hd bound
  let i : Input := ⟨⟨d,m,C,q⟩,hd,bound⟩
  exact ⟨(S.job i).solution main,(S.job i).complete main,run i⟩

end GI.LogSquared.Explicit.Wire
end
