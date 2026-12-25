module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cuts.Weighted

@[expose] public section

/-!
# Materializing the split payload

Each cut is evaluated on precisely the original list of spanning
vectors. Its matrix is stored in the same row order as the input to
the recursive split program. The count and all indices come from the
computed parent row.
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

theorem matrix (j : ∀ i, Fin (r i).branch.b) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Codec.nat.list.list.put
      (linearRows (x i).N ((r i).branch.system.cut (j i)))) := by
  have w := (Split.Presentation.affine h.ready.data).endImages
    (fun i => (r i).branch.system.cut (j i)) (h.projector j hj)
  apply w.congr
  intro i
  simp only [Elimination.rows,linearRows,List.map_map]
  rfl

theorem output :
    Word Γ (fun i => Codec.nat.list.list.list.put (matrices (x i) (r i))) := by
  let l := fun i => List.finRange (r i).branch.b
  let n := fun i => (l i).length
  have hn : Num Γ n := h.classes.congr fun i => List.length_finRange.symm
  have hj : Num (Γ.bindFin n) (fun z => ((l z.1).get z.2).val) := by
    apply (Num.finIndex Γ n).congr
    intro z
    simp only [l,List.get_eq_getElem,List.getElem_finRange]
    rfl
  have b := (h.liftFin n).matrix (fun z => (l z.1).get z.2) hj
  have w := Affine.collect (X := fun i => Fin (r i).branch.b) Codec.nat.list.list
    l (fun i j => linearRows (x i).N ((r i).branch.system.cut j)) hn b
  apply w.congr
  intro i
  rw [matrices,List.ofFn_eq_map]

end Given

theorem scanned {c : q.A.Candidate} {r : q.A.Restriction} (h : c.scan = some r) :
    values r = entries c := by
  rw [Candidate.scan] at h
  split at h
  · cases h
    rfl
  · cases h

theorem output (h : Ready Γ x) (c : ∀ i, (x i).A.Candidate)
    (hc : Word Γ (fun i => listWord (x i) (c i).gens))
    (r : ∀ i, (x i).A.Restriction) (hr : ∀ i, (c i).scan = some (r i)) :
    Word Γ (fun i => code (x i) (.inr (r i))) := by
  have b : Given Γ x r := ⟨h,(roster h c hc).congr fun i =>
    congrArg (Elimination.rows (tests (x i))) (scanned (hr i)).symm⟩
  exact (Num.const Γ 1).put.append b.output

end Cuts

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

