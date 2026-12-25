module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Roots
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Center

@[expose] public section

/-!
# Computing the ordered projector list for a relative candidate

The candidate lives in a denoted group. Only its lifted generators
are passed to the matrix algorithm. Its center has the same spanning
rows as the center of the commutant computed on those generators.
Reducedness is supplied by the relative model itself.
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

abbrev Label (c : q.A.Candidate) := Types.Index q.A.linear c.B
abbrev center (c : q.A.Candidate) := Types.center q.A.linear c.B
abbrev entries (c : q.A.Candidate) := c.points.map fun b => b.val.val
abbrev tests (q : Jobs.Transport.Query) := q.N.coords.endomorphisms.tests

variable (h : Ready Γ x) (c : ∀ i, (x i).A.Candidate)
    (hc : Word Γ (fun i => listWord (x i) (c i).gens))

include h hc

theorem visible : GI.RAM.Quartic.Inspect.Visible Γ (fun i => (c i).data) := by
  have a := Split.Presentation.affine h.data
  refine ⟨h.data.prime,?_,?_,?_⟩
  · exact a.endOne.congr fun i =>
      (Affine.Inspect.row_eq (x i).N.coords.endomorphisms _ _ (c i).span 1).symm
  · apply (a.typeRows (fun i => Regular.Layers.Affine.Build.view (x i).N (h.ordered i))
      (fun i => (c i).gens) hc).congr
    intro i
    rw [Candidate.data,Affine.Inspect.rows_eq,Affine.Inspect.gens_eq]
  intro β Δ e inc T S ht hs
  have b := a.pull (Δ := Δ) e inc.port inc.value
  have t := ht.congr fun z => Affine.Inspect.row_eq (x (e z)).N.coords.endomorphisms _ _
    (c (e z)).span (T z)
  have s := hs.congr fun z => Affine.Inspect.row_eq (x (e z)).N.coords.endomorphisms _ _
    (c (e z)).span (S z)
  exact (b.endMul (fun z => (T z).val) (fun z => (S z).val) t s).congr fun z =>
    (Affine.Inspect.row_eq (x (e z)).N.coords.endomorphisms _ _
      (c (e z)).span (T z * S z)).symm

theorem roster :
    Word Γ (fun i => Elimination.rows (tests (x i)) (entries (c i))) := by
  let : ∀ i, DecidableEq (center (c i)) := fun i => (c i).data.decEq
  have : ∀ i, Finite (center (c i)) := fun i => (c i).finite
  have : ∀ i, IsReduced (center (c i)) := fun i => (c i).reduced
  apply (visible h c hc).labels.congr
  intro i
  rw [Candidate.data,Affine.Inspect.rows_eq,entries,Candidate.points,List.map_map,List.map_map]
  rfl

theorem size : Num Γ (fun i => (c i).points.length) := by
  apply (Elimination.count (roster h c hc)).congr
  intro i
  exact List.length_map _

theorem empty : Num Γ (fun i => bit ((c i).scan = none)) := by
  apply (bit_isZero ((size h c hc).sub (Num.const Γ 1))).congr
  intro i
  apply congrArg bit
  apply propext
  rw [Nat.sub_eq_zero_iff_le,Candidate.scan]
  split
  · simp [not_le.mpr ‹_›]
  · simp [le_of_not_gt ‹_›]

end Cuts

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

