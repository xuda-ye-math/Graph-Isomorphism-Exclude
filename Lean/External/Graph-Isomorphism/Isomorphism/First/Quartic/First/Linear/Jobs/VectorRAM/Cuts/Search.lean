module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cuts.Numbering
public import GIMachine.First.Atom.Rename.Labels

@[expose] public section

/-!
# Computing the parent row of the maximal partition

The action on projectors need not be faithful. The maximal partition
program takes the numbered permutation list itself and never asks for
a separate faithful representation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

namespace Cuts

open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.Abelian

variable {q : Jobs.Transport.Query}

namespace Given

variable {r : ∀ i, (x i).A.Restriction} (h : Given Γ x r)

include h

open GI.RAM.First.Maximal

theorem partition : Word Γ (fun i => Codec.nat.put (r i).branch.b ++
    (Codec.nat.vector (r i).points.length).put (Cuts.parent (r i))) := by
  refine Align.service GI.RAM.First.Maximal.program GI.RAM.First.Maximal.fee GI.RAM.First.Maximal.poly_fee ?_ (h.count.put.append h.generators)
  intro k i t ht u hl hh
  have g := GI.RAM.First.Maximal.run k (RightAction.ofPerm (perm (r i)))
    (r i).roster.generators (numbered (r i)) (Cuts.search (r i)) u hl hh
  rw [RightAction.toPerm_ofPerm,(parent_eq (r i)).1,(parent_eq (r i)).2] at g
  apply g.mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  change (Codec.nat.put (r i).points.length ++
    (Codec.nat.put ((r i).roster.generators.map (perm (r i))).length ++
      ((r i).roster.generators.map (perm (r i))).flatMap
        (Codec.permutation (r i).points.length).put)).length ≤ t at ht
  rw [List.length_append,List.length_append,Codec.nat_length,Codec.nat_length,List.length_map] at ht
  unfold Least.size
  omega

theorem classes : Num Γ (fun i => (r i).branch.b) :=
  h.partition.headField.congr (fun _ => field_zero _ _)

theorem parents : Atom.Rename.Row Γ (fun i => Cuts.parent (r i)) := by
  apply (h.partition.afterFields (Num.const _ 2)).congr
  intro i
  rw [Restrict.after_succ]
  exact Restrict.after_one _ _

end Given

end Cuts

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

