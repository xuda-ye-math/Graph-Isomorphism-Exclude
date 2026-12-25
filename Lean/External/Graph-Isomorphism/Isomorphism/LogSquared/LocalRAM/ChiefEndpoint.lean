module

public import Isomorphism.LogSquared.LocalRAM.ChiefFields

@[expose] public section

/-! # Transporting both endpoints of every chief factor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.RAM.Quartic.Aligned.Common
open Refinement GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α}

namespace Endpoints

section Chains
variable {G H : Type} [Group G] [Group H] {b n s d : ℕ}
    (a : G →* Perm n) (D : Projection d s b H G)

def lists : {K : Subgroup G} → Chain G b K → List (List G)
  | _, .top => []
  | _, @Chain.step _ _ _ _ _ _ _ A tail => A.lower :: A.upper :: lists tail

variable {K : Subgroup G} (C : Chain G b K)

theorem size : (lists C).length = 2*C.depth := by
  induction C with
  | top => rfl
  | step A tail ih => simp only [lists,List.length_cons,ih,Chain.depth]; omega

theorem fields_eq : fields ((lists C).map (nodeCode a)) = Refinement.tape a C := by
  induction C with
  | top => rfl
  | step A tail ih =>
    rw [lists,List.map_cons,List.map_cons,Refinement.tape,record,← ih,List.append_assoc]
    rfl

theorem preimage : lists (D.chain C) = (lists C).map D.generators := by
  induction C with
  | top => rfl
  | step A tail ih =>
    rw [Projection.chain,lists,ih,lists,List.map_cons,List.map_cons]
    rfl

end Chains

end Endpoints

end GI.LogSquared.Wide.Wire.TablesRun
end
