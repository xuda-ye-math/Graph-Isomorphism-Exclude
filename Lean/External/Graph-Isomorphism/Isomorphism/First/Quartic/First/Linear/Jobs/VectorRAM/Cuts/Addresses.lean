module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cuts.Labels

@[expose] public section

/-!
# Addressing isotypic projectors

The addresses follow the given list exactly. Reading a row is a lookup.
The reverse operation sums the indices weighted by equality of their
endomorphisms. There is one match because the list is a full set of
distinct projectors.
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

abbrev Point (r : q.A.Restriction) := Types.Index q.A.linear r.B
abbrev values (r : q.A.Restriction) := r.points.map fun b => b.val.val

def address (r : q.A.Restriction) : Point r ≃ Fin r.points.length :=
  let _ := q.A.indexEq r.B
  { toFun := fun b => ⟨_,List.idxOf_lt_length_of_mem (r.covers b)⟩
    invFun := r.points.get
    left_inv := fun _ => List.idxOf_get _
    right_inv := fun j => Fin.ext (List.get_idxOf r.distinct j) }

theorem order (r : q.A.Restriction) :
    r.points.map (address r) = List.finRange r.points.length := by
  let _ := q.A.indexEq r.B
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange]
  intro j hj hj'
  rw [List.getElem_map,List.getElem_finRange]
  exact Fin.ext (List.get_idxOf r.distinct ⟨j,by simpa using hj⟩)

theorem address_sum (r : q.A.Restriction) (b : Point r) :
    (∑ j, bit (((address r).symm j).val.val = b.val.val) * j.val) = (address r b).val := by
  rw [Finset.sum_eq_single (address r b)]
  · rw [Equiv.symm_apply_apply,bit_true rfl,one_mul]
  · intro j _ hj
    have ne : ((address r).symm j).val.val ≠ b.val.val := fun he =>
      hj ((address r).symm_apply_eq.mp (Subtype.ext (Subtype.ext he)))
    rw [bit_false ne,zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

structure Given (Γ : Context α) (x : α → Jobs.Transport.Query)
    (r : ∀ i, (x i).A.Restriction) : Prop where
  ready : Ready Γ x
  rows : Word Γ (fun i => Elimination.rows (tests (x i)) (values (r i)))

namespace Given

variable {r : ∀ i, (x i).A.Restriction} (h : Given Γ x r)

include h

theorem liftFin (n : α → ℕ) : Given (Γ.bindFin n) (fun z => x z.1) (fun z => r z.1) :=
  ⟨h.ready.liftFin n,h.rows.liftFin n⟩

theorem count : Num Γ (fun i => (r i).points.length) :=
  (Elimination.count h.rows).congr fun _ => List.length_map _

theorem lookup (j : ∀ i, Fin (r i).points.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.row (tests (x i))
      (((address (r i)).symm (j i)).val.val)) := by
  have hw := (Split.Presentation.affine h.ready.data).endWidth
  have w := Elimination.row_at (p := fun i => (x i).p)
    (V := fun i => Module.End (ZMod (x i).p) (x i).N.V)
    (cs := fun i => tests (x i)) (xs := fun i => values (r i)) hw h.rows
    (i := fun i => ⟨(j i).val,by rw [values,List.length_map]; exact (j i).isLt⟩) hj
  apply w.congr
  intro i
  simp only [values,List.get_eq_getElem,List.getElem_map]
  rfl

theorem locate (b : ∀ i, Point (r i))
    (hb : Word Γ (fun i => Elimination.row (tests (x i)) (b i).val.val)) :
    Num Γ (fun i => (address (r i) (b i)).val) := by
  let n := fun i => (r i).points.length
  have j := Num.finIndex Γ n
  have hw := (h.liftFin n).lookup Sigma.snd j
  have hit := GI.RAM.Quartic.Inspect.equal
    (p := fun z : Σ i, Fin (n i) => (x z.1).p)
    (V := fun z => Module.End (ZMod (x z.1).p) (x z.1).N.V)
    (fun z => (x z.1).N.coords.endomorphisms)
    (fun z => ((address (r z.1)).symm z.2).val.val)
    (fun z => (b z.1).val.val) hw (hb.liftFin n)
  apply (Num.sumFin h.count (f := fun i j =>
    bit (((address (r i)).symm j).val.val = (b i).val.val) * j.val) (hit.mul j)).congr
  exact fun i => address_sum (r i) (b i)

end Given

end Cuts

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

