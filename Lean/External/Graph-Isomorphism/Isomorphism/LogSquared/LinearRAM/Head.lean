module

public import Isomorphism.LogSquared.LinearRAM.Children
public import GIMachine.Quartic.Binary.Basic

@[expose] public section

/-! # The empty local action in a principal table costs one zero per generator -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z

open GI.Quartic.OrdinaryRAM
open GI.LogSquared.Wide.Focused
open GI.Faithful.Linked

private theorem empty_list {G : Type} [Group G] (l : List G) :
    (l.map (1 : G →* Perm 0)).flatMap (Codec.permutation 0).put =
      List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatMap_cons,ih,List.length_cons,List.replicate_succ]
    rfl

theorem headGiven {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (a : α → ℕ)
    (hn : Num Γ s) (hp : PermList Γ (fun i => (R i).gens.map (R i).action)) :
    TableLocal.Given Γ R (fun i => (Equations.head (R i) (a i)).split) := by
  refine ⟨hn,Num.const _ 0,hp,?_⟩
  have hc : Num Γ (fun i => (R i).gens.length) :=
    hp.count.congr fun i => List.length_map _
  exact PermList.build (hc.congr fun i => (List.length_map _).symm)
    ((GI.RAM.Quartic.Binary.zeros hc).congr fun i => (empty_list (R i).gens).symm)

end GI.LogSquared.Wide.Wire.LinearPlay
end
