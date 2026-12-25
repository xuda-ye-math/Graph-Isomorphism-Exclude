module

public import GIReduce.LogSquared.Positions.TreePassiveRoundEndpoint

@[expose] public section

/-!
# Return an endpoint to the new panel with its original field, algebra and module bases
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {G X I R Z : Type} [Group G] [Group R] {T : I → Type} [∀ i, Group (T i)]
    {p d : ℕ} [Fact p.Prime] {α : Type} (j : Cyclic (ZMod p) G d α)
    (D : Domain G X) (E : Domain R Z) (f : G →* ((∀ i, T i) × R))

structure JobBases where
  e : ℕ
  m : ℕ
  n : ℕ
  field : Basis (Fin e) (ZMod p) j.F
  coeff : Basis (Fin m) j.F j.C
  space : Basis (Fin n) j.F j.V

def descends : Prop := scalarFibre j.task (f.comp j.incl).rangeRestrict

variable [Fintype X] [DecidableEq X] [DecidableEq G] [Fintype Z] [DecidableEq Z]
    [Fintype I] [DecidableEq I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [DecidableEq R] (h : descends j f)

def labelledEndpoint : Cyclic (ZMod p) (Full T Z) d α :=
  (fibreImage j D (newDomain E T) f h).along (newLabels E T) (newLabels_injective E)

theorem labelled_solvable [Group.IsSolvable R] :
    Group.IsSolvable (perm (labelledEndpoint j D E f h).incl).toPerm.range :=
  newLabels_solvable E (fibreImage j D (newDomain E T) f h).incl

end Passive

end Mixed
end GI.LogSquared.Positions
end

