module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.ProductOrder

@[expose] public section

/-!
# The native table with prescribed rows

The number of rows and the action on their indices depend only on
the lists of lines and their right actions. In particular, the internal
numbering of a finite label type is absent from the final formula.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates GI.FiniteAlgebra Decompose.Effective
open Join.Quartic GI.Bound.CurrentTop

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] (C : N.Chief)
    (f : Basis (Fin k) (ZMod p) N.powerBase.K) (lines : ∀ j, C.NativeLines j)
    (s : List C.activeSlots) (t : List C.otherSlots) (hs : Listing s) (ht : Listing t)
    {n : C.otherSlots → ℕ} [∀ j, NeZero (n j)] (e : ∀ j, Fin (n j) ≃ (lines j).I)
    [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors)

def listedTable :
    {T : Coordinate.LocalTable N (20282 * eta d) N.dimension //
      N.action.left.ker ≤ T.plan.chart.labels.toPerm.ker} :=
  C.orderedTable hd main (C.nativeData f lines s t hs ht)
    (rowOrder (π := C.activePerm) (C.refined N.powerBase.K) lines e t ht)

theorem listed_count :
    (C.listedTable f lines s t hs ht e hd main).val.plan.chart.count =
      (indices n t).length := rfl

theorem listed_action (r : Fin (indices n t).length) (g : N.G) (j : C.otherSlots) :
    let A := (C.listedTable f lines s t hs ht e hd main).val.plan.chart.labels
    e j ((indices n t).get (A.act r g) j) =
      (lines j).labels.act (e j ((indices n t).get r j)) g := by
  let S := C.refined N.powerBase.K
  let D := (scheme (π := C.activePerm) S lines).family
  let E := labelOrder (π := C.activePerm) S lines e t ht
  change (E (E.symm (D.numbering (D.numbering.symm
      (D.labels.act (D.numbering (D.numbering.symm (E r))) g)))) (.inr j)) =
    D.labels.act (E r) g (.inr j)
  rw [D.numbering.apply_symm_apply,D.numbering.apply_symm_apply,E.apply_symm_apply]

/-- Once the line motions have been computed, one lookup in the
ordered list gives the image of a row. -/
theorem listed_index (r : Fin (indices n t).length) (g : N.G)
    (w : ∀ j, Fin (n j) → Fin (n j))
    (hw : ∀ j i, e j (w j i) = (lines j).labels.act (e j i) g) :
    let A := (C.listedTable f lines s t hs ht e hd main).val.plan.chart.labels
    (A.act r g).val = (indices n t).idxOf (fun j => w j ((indices n t).get r j)) := by
  let A := (C.listedTable f lines s t hs ht e hd main).val.plan.chart.labels
  have h : (indices n t).get (A.act r g) = fun j => w j ((indices n t).get r j) := by
    funext j
    apply (e j).injective
    exact (C.listed_action f lines s t hs ht e hd main r g j).trans (hw j _).symm
  exact (List.get_idxOf (indices_listing n ht).nodup (A.act r g)).symm.trans
    (congrArg (indices n t).idxOf h)

theorem listed_permutation (r : Fin (indices n t).length) (g : N.G)
    (w : ∀ j, Fin (n j) → Fin (n j))
    (hw : ∀ j i, e j (w j i) = (lines j).labels.act (e j i) g⁻¹) :
    let A := (C.listedTable f lines s t hs ht e hd main).val.plan.chart.labels
    (A.toPerm g r).val = (indices n t).idxOf (fun j => w j ((indices n t).get r j)) :=
  C.listed_index f lines s t hs ht e hd main r g⁻¹ w hw

end GI.Vector.Affine.Frame.Chief
