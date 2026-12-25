module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Blocks
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Listed

@[expose] public section

/-!
# Locating the rows in the original fourth power

At an ordered row use the complementary projector onto that label.
Its intertwining test gives the exact action on the ordered rows. A
test of its output gives equality of the corresponding coordinates.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition.Scheme.OrderedSlots

open GI.FiniteAlgebra Module

variable {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : LinearRight F G U} {D : Decomposition ρ} {S : D.Scheme}

theorem live (B : S.OrderedSlots) (j : S.family.I) : Nontrivial (S.family.W j) := by
  have h : 0 < (B.labels j).1 := by
    rw [B.width_eq]
    exact Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (NeZero.ne _)
  exact ⟨⟨(B.labels j).2 ⟨0,h⟩,0,(B.labels j).2.ne_zero _⟩⟩

end GI.Vector.Coordinates.Decomposition.Scheme.OrderedSlots

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates GI.FiniteAlgebra Decompose.Effective
open Join.Quartic GI.Bound.CurrentTop

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] (C : N.Chief)
    (f : Basis (Fin k) (ZMod p) N.powerBase.K) (lines : ∀ j, C.NativeLines j)
    (s : List C.activeSlots) (t : List C.otherSlots) (hs : Listing s) (ht : Listing t)
    {n : C.otherSlots → ℕ} [∀ j, NeZero (n j)] (e : ∀ j, Fin (n j) ≃ (lines j).I)

def projector (r : Fin (indices n t).length) : End N.powerBase.K (N.ExtendedFourth N.powerBase.K) :=
  (sections (π := C.activePerm) (C.refined N.powerBase.K) lines).block
    (labelOrder (π := C.activePerm) (C.refined N.powerBase.K) lines e t ht r)

theorem projector_idem (r : Fin (indices n t).length) :
    C.projector lines t ht e r * C.projector lines t ht e r = C.projector lines t ht e r :=
  (sections (π := C.activePerm) (C.refined N.powerBase.K) lines).idem _

theorem projector_orthogonal (r u : Fin (indices n t).length) (h : r ≠ u) :
    C.projector lines t ht e r * C.projector lines t ht e u = 0 :=
  (sections (π := C.activePerm) (C.refined N.powerBase.K) lines).orthogonal _ _
    ((labelOrder (π := C.activePerm) (C.refined N.powerBase.K) lines e t ht).injective.ne h)

variable [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors)

theorem projector_action (r u : Fin (indices n t).length) (g : N.G) :
    let A := (C.listedTable f lines s t hs ht e hd main).val.plan.chart.labels
    let T := (N.actionOver N.powerBase.K).act g
    A.act r g = u ↔ T * C.projector lines t ht e r = C.projector lines t ht e u * T := by
  let S := C.refined N.powerBase.K
  let D := (scheme (π := C.activePerm) S lines).family
  let E := labelOrder (π := C.activePerm) S lines e t ht
  have h : ∀ i, Nontrivial (D.W i) := (C.nativeSlots lines s t hs ht).live
  refine Iff.trans ?_ ((sections (π := C.activePerm) S lines).move_iff h (E r) (E u) g)
  change (E.symm (D.numbering (D.numbering.symm
    (D.labels.act (D.numbering (D.numbering.symm (E r))) g))) = u) ↔ _
  rw [D.numbering.apply_symm_apply,D.numbering.apply_symm_apply,Equiv.symm_apply_eq]

set_option maxHeartbeats 800000 in
theorem projector_read (r : Fin (indices n t).length) (x y : N.V) :
    let A := (C.listedTable f lines s t hs ht e hd main).val.plan.chart
    A.read r x = A.read r y ↔
      C.projector lines t ht e r (N.powerOver N.powerBase.K x) =
        C.projector lines t ht e r (N.powerOver N.powerBase.K y) := by
  let S := C.refined N.powerBase.K
  let D := (scheme (π := C.activePerm) S lines).family
  let E := labelOrder (π := C.activePerm) S lines e t ht
  let P := sections (π := C.activePerm) S lines
  have hk : Fintype.card D.I ≤ N.dimension^132 :=
    (C.displayedTable hd main (C.nativeData f lines s t hs ht)).val.plan.chart.small
  let i := D.numbering.symm (E r)
  refine Iff.trans ?_ (P.same_value (E r) _ _).symm
  change (D.chartOver hk).read i x = (D.chartOver hk).read i y ↔ _
  rw [D.chart_read, D.chart_read]
  exact Iff.of_eq (congrArg (fun a => D.q a (N.powerOver N.powerBase.K x) =
    D.q a (N.powerOver N.powerBase.K y)) (D.numbering.apply_symm_apply (E r)))

end GI.Vector.Affine.Frame.Chief
