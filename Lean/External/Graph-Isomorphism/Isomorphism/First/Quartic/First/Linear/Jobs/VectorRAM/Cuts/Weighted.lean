module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cuts.Search
public import GIMachine.Quartic.Field.Sum

@[expose] public section

/-!
# Summing the projectors in a class

Reindex by the complete address range. The class number tells which
rows to keep, and the sum is taken in the prime field. This computes
the cut itself, without assuming that any supplied spanning list is a
basis.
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

abbrev End (q : Jobs.Transport.Query) := Module.End (ZMod q.p) q.N.V

def term (r : q.A.Restriction) (j : Fin r.branch.b) (i : Fin r.points.length) : End q :=
  if parent r i = j.val then ((address r).symm i).val.val else 0

theorem sum_eq (r : q.A.Restriction) (j : Fin r.branch.b) :
    (∑ i, term r j i) = r.branch.system.cut j := by
  let _ := q.A.indexEq r.B
  change _ = ∑ b ∈ r.points.toFinset, if label r b = j then b.val.val else 0
  refine Finset.sum_bij (fun i _ => (address r).symm i) ?_ ?_ ?_ ?_
  · exact fun i _ => List.mem_toFinset.mpr (r.covers _)
  · exact fun _ _ _ _ eq => (address r).symm.injective eq
  · exact fun b _ => ⟨address r b,Finset.mem_univ _,Equiv.symm_apply_apply _ _⟩
  intro i _
  change (if (label r ((address r).symm i)).val = j.val then _ else _) =
    (if label r ((address r).symm i) = j then _ else _)
  simp only [Fin.val_inj]

namespace Given

variable {r : ∀ i, (x i).A.Restriction} (h : Given Γ x r)

include h

theorem weight (j : ∀ i, Fin (r i).branch.b)
    (k : ∀ i, Fin (tests (x i)).length) (t : ∀ i, Fin (r i).points.length)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val))
    (ht : Num Γ (fun i => (t i).val)) :
    Coeff Γ (fun i => (tests (x i)).get (k i) (term (r i) (j i) (t i))) := by
  have e := Elimination.value_at (p := fun i => (x i).p) (V := fun i => End (x i))
    (cs := fun i => tests (x i)) (x := fun i => ((address (r i)).symm (t i)).val.val)
    (j := k) (h.lookup t ht) hk
  have c := h.parents.read (i := t) ht
  apply (Coeff.iteEq c hj e (Coeff.zero Γ (fun i => (x i).p))).congr
  intro i
  by_cases eq : parent (r i) (t i) = (j i).val <;> simp [term,eq]

theorem scalar (j : ∀ i, Fin (r i).branch.b) (k : ∀ i, Fin (tests (x i)).length)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Coeff Γ (fun i => (tests (x i)).get (k i) ((r i).branch.system.cut (j i))) := by
  let n := fun i => (r i).points.length
  have w := (h.liftFin n).weight (fun z => j z.1) (fun z => k z.1) Sigma.snd
    (hj.liftFin n) (hk.liftFin n) (Num.finIndex Γ n)
  apply (Coeff.sum h.ready.data.prime h.count (x := fun i t =>
    (tests (x i)).get (k i) (term (r i) (j i) t)) w).congr
  intro i
  rw [← map_sum,sum_eq]

theorem projector (j : ∀ i, Fin (r i).branch.b) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.row (tests (x i)) ((r i).branch.system.cut (j i))) := by
  let n := fun i => (tests (x i)).length
  exact Elimination.write_row (p := fun i => (x i).p) (V := fun i => End (x i))
    (cs := fun i => tests (x i)) (x := fun i => (r i).branch.system.cut (j i))
    (Split.Presentation.affine h.ready.data).endWidth
    ((h.liftFin n).scalar (fun z => j z.1) Sigma.snd (hj.liftFin n) (Num.finIndex Γ n))

end Given

end Cuts

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

