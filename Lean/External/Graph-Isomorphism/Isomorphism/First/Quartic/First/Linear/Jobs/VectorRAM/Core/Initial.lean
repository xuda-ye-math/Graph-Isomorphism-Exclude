module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Roots

@[expose] public section

/-!
# Initializing the cyclic-core walk

The radical of the top kernel has solvable linear image. Apply the
regular probe to its generators and project the resulting generators
through both subgroup inclusions. We preserve the separate reductions
at both levels and the final reduction in the initial state.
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

open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Initial

open GI.Vector.Homogeneous.Terminal.Radical

abbrev radicalRows (q : Jobs.Transport.Query) := Terminal.Radical.Linear.rows (K q)
abbrev L (q : Jobs.Transport.Query) := (K q).restrict (radicalRows q)

def probe (q : Jobs.Transport.Query) (ho : q.N.points.Nodup) : RegularKernel.Scene where
  q := q
  ordered := ho
  G := (L q).G
  into := (H q).subtype.comp (listGroup (radicalRows q)).subtype
  faithful := (H q).subtype_injective.comp (listGroup (radicalRows q)).subtype_injective
  s := (L q).gens
  full := (L q).generated
  soluble := (Operator.frame (L q) (Terminal.Radical.Linear.soluble (K q))).solvable

theorem projected_radical (q : Jobs.Transport.Query) (ho : q.N.points.Nodup) :
    (probe q ho).s.map (probe q ho).act = (radicalRows q).map (sub q).act :=
  show (L q).gens.map (fun g => (sub q).act g.val) = _ from
  List.map_map.symm.trans (congrArg (List.map (sub q).act)
    (Solvable.Additive.member_projection _ (radicalRows q) rfl))

abbrev raw (q : Jobs.Transport.Query) :=
  (Operator.kernel (L q) (Terminal.Radical.Linear.soluble (K q))).map
    (listGroup (radicalRows q)).subtype

theorem kernel_projected (q : Jobs.Transport.Query) (ho : q.N.points.Nodup) :
    (probe q ho).kernel.map (probe q ho).act = (raw q).map (sub q).act := by
  erw [raw,List.map_map]
  rfl

abbrev hidden (q : Jobs.Transport.Query) :=
  (Terminal.Radical.Linear.kernel (K q)).map (H q).subtype

theorem hidden_projected (q : Jobs.Transport.Query) :
    (Terminal.Radical.Linear.kernel (K q)).map (sub q).act = (hidden q).map (cover q.N) := by
  erw [hidden,List.map_map]
  rfl

variable (h : Ready Γ x) (compute : Radical.Computes)

include h compute

theorem input : RegularKernel.Input Γ (fun i => probe (x i) (h.ordered i)) :=
  ⟨h.data,Word.congr (radical h compute) fun i =>
    congrArg (Codec.permutation _).list.put (projected_radical (x i) (h.ordered i)).symm⟩

theorem relations : PermList Γ (fun i => (raw (x i)).map (sub (x i)).act) :=
  Word.congr (input h compute).solve fun i =>
    congrArg (Codec.permutation _).list.put (kernel_projected (x i) (h.ordered i))

theorem reduced : PermList Γ (fun i => (hidden (x i)).map (cover (x i).N)) :=
  Word.congr (Atom.Probe.short (fun i => sub (x i)) (fun i => raw (x i))
    h.data.degree (relations h compute)) fun i =>
    congrArg (Codec.permutation _).list.put (hidden_projected (x i))

theorem denominator : PermList Γ (fun i => (x i).A.denominator.map (cover (x i).N)) :=
  Atom.Probe.short (fun i => view (x i)) (fun i => hidden (x i)) h.data.degree
    (reduced h compute)

omit h in
theorem initializes : Initializes := by
  intro α Γ x h
  have rows := Atom.Probe.short (fun i => view (x i)) (fun i => (x i).A.denominator)
    h.data.degree (denominator h compute)
  exact ⟨rows,rows⟩

end Initial

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

