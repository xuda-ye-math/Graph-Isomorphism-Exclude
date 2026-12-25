module

public import GIReduce.LogSquared.Positions.TreeDualImageAffine

@[expose] public section

/-!
# Each probe reads a single old factor and has its exact ambient order as cap
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {H X : Type} [Group H] [Group X] [Finite X] (u : H →* X)

def localProbe : Cut.Probe H := by
  classical
  let _ := Fintype.ofFinite X
  exact Cut.factorProbe ((MonoidHom.pi (fun _ : Unit => u)).prod (1 : H →* Unit)) ()

theorem probe_cap : (localProbe u).cap = Nat.card X := by
  classical
  let _ := Fintype.ofFinite X
  exact Nat.card_eq_fintype_card.symm

theorem probe_ker : (localProbe u).view.toPerm.ker = u.ker :=
  Cut.read_ker ((MonoidHom.pi (fun _ : Unit => u)).prod (1 : H →* Unit)) ()

variable {I : Type} {T : I → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    (v : ∀ i, H →* T i)

theorem probe_joint (l : List I) (tail : List (Cut.Probe H)) (h : H) :
    h ∈ Cut.joint (l.map (fun i => localProbe (v i)) ++ tail) ↔
      (∀ i ∈ l, v i h = 1) ∧ h ∈ Cut.joint tail := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.cons_append,Cut.joint,mem_inf,probe_ker,
      MonoidHom.mem_ker,ih,List.forall_mem_cons,and_assoc]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

