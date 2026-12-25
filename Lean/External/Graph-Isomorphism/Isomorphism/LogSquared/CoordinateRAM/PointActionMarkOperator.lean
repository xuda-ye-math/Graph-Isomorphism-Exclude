module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkLift
public import Isomorphism.LogSquared.CoordinateRAM.PointActionPermutationOne
public import GIMachine.Quartic.Affine.Spectral.Arithmetic

@[expose] public section

/-! # Compute the normalized fourth power with a separate identity case -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))



abbrev liftedOperator (v : ChiefJob) (a : v.D.activeSlots) (u : v.D.slotFix a)
    (k : ℕ) (t : Perm k) : Physical.ActiveEnd v.D a :=
  if t = 1 then 1 else (SlotFrame.moved v.D a u).toLinearMap

theorem lift_one (v : ChiefJob) (a : v.D.activeSlots) (u : v.D.slotFix a)
    (k : ℕ) (t : Perm k) (ht : t = 1) : liftedOperator v a u k t = 1 :=
  ite_eq_left ht

theorem lift_other (v : ChiefJob) (a : v.D.activeSlots) (u : v.D.slotFix a)
    (k : ℕ) (t : Perm k) (ht : t ≠ 1) :
    liftedOperator v a u k t = (SlotFrame.moved v.D a u).toLinearMap :=
  ite_eq_right ht

include h in
theorem liftedTable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (u : ∀ b, (y b).D.slotFix (a b))
    (hu : Scan.Table Γ (fun b => (y b).act (u b).val))
    (k : α → ℕ) (hk : Num Γ k) (t : ∀ b, Perm (k b)) (ht : Scan.Table Γ t) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => List.finRange (SlotFrame.extent (y b).D (a b)))
      (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (a b))
        (liftedOperator (y b) (a b) (u b) (k b) (t b))) := by
  let P := fun b => t b = 1
  apply cases_word (P := P) (permutationOne hk t ht)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have d := h.pull e inc
    have l := (extent (layers d) (fun z => a (e z)) (ha.weaken inc)).congr
      (fun _ => List.length_finRange.symm)
    apply Word.congr (Spectral.Table.constOne (d.data.scalarBasis (fun z => (y (e z)).D))
      l (fun _ => ⟨List.nodup_finRange _,List.mem_finRange⟩))
    intro z
    let F := LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y (e z)).D (a (e z)))
    have m := lift_one (y (e z)) (a (e z)) (u (e z)) (k (e z)) (t (e z)) z.property
    exact congrArg (Spectral.encode (y (e z)).D.scalarBasis
      (List.finRange (SlotFrame.extent (y (e z)).D (a (e z)))))
      ((congrArg F m).trans (map_one F)).symm
  let e := @Subtype.val α (fun b => ¬P b)
  apply Word.congr (Word.reindex (measuredTable h a ha u hu) e)
  intro z
  let F := LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y (e z)).D (a (e z)))
  have m := lift_other (y (e z)) (a (e z)) (u (e z)) (k (e z)) (t (e z)) z.property
  exact congrArg (Spectral.encode (y (e z)).D.scalarBasis
    (List.finRange (SlotFrame.extent (y (e z)).D (a (e z))))) (congrArg F m.symm)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
