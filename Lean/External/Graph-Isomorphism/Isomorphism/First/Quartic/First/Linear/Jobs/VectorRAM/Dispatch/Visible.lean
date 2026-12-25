module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Outcome
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Stop
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Inputs
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Screen
public import GIMachine.Quartic.Affine.Probe.Result
public import GIMachine.Quartic.Affine.Seed.Input
public import GIMachine.Quartic.Aligned.Common.Response

@[expose] public section

/-!
# Computing and unpacking the simple screen

The orbit limit uses the unary power of two, recovered by capped
doubling under the enumeration allowance. A positive answer to the first test carries a second bit.
When that bit announces a perfect section, two variable-length lists
follow in the original numbering of permutations.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {T : Schedule}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

open GI.Quartic.OrdinaryRAM.Regular

namespace Screen

variable {A : Settings T} {y : α → Case A}

open GI.RAM.Quartic.Aligned.Common
open Layers.Affine.Route (summary shape)

namespace Case

variable (y : Case A)

abbrev word := summary y.b.act y.outcome
abbrev shapeWord (s : y.b.x.Shape) := shape y.b.act s

end Case

namespace Given

variable (h : Given Γ y)
include h

theorem smallScale : Num Γ (fun i => (Scales.mk (y i).x.d).W) :=
  GI.Quartic.OrdinaryRAM.Timing.short_visible h.ambient.core.degree h.ambient.core.five
    h.ambient.core.scale

theorem decision (size : Num Γ (fun i => (y i).x.size)) :
    Word Γ (fun i => (y i).word) :=
  Layers.Affine.Route.screen h.affine (fun i => (y i).b.view) (fun i => (y i).simple)
    Affine.Probe.computes (h.smallScale.mul size)

theorem seed (w : ∀ i, (y i).b.x.Seed)
    (hn : ∀ i, ¬ GI.Vector.Affine.Principal (y i).b.M.action (y i).b.x.f)
    (word : Word Γ (fun i => (y i).shapeWord (.perfect (w i) (hn i)))) :
    Affine.Seed.Input Γ (M := fun i => (y i).b.M)
      (fun i => (y i).b.act) (fun i => (y i).b.x) w := by
  let act := fun i => (y i).b.act
  let lo := fun i => (w i).lower.gens.map (act i)
  let hi := fun i => (w i).upper.gens.map (act i)
  let code := fun i => Codec.permutation (y i).x.parent.n
  let last := fun i => (code i).put (act i (w i).seed)
  let middle := fun i => (code i).list.put (hi i) ++ last i
  have raw : Word Γ (fun i => (code i).list.put (lo i) ++ middle i) := by
    apply (word.drop (Num.const Γ 1)).congr
    intro i
    exact List.append_assoc _ _ _
  obtain ⟨low,tail⟩ := split_list lo middle h.affine.degree raw
  obtain ⟨high,endWord⟩ := split_list hi last h.affine.degree tail
  exact ⟨fun i => ⟨(y i).b.view⟩,h.affine.degree,h.affine.perms,low,high,endWord⟩

end Given

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM
