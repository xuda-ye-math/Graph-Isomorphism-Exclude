module

public import Isomorphism.LogSquared.FrameRAM.PassiveCall
public import GIReduce.LogSquared.Positions.TreePassiveRoundActionKernel

@[expose] public section

/-! # A bounded quotient for finding the radical, with no restriction on passive primes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions
namespace MatrixImage
variable (v : Node)


abbrev projection := matrixRead v.axes
abbrev quotient := (projection v).rangeRestrict
abbrev parameter := Nat.card v.axes.Vectors + 5

theorem gamma : GammaHat (parameter v) (projection v).range := by
  let _ : ∀ i, Fintype (v.axes.V i) := v.v.P.vectors
  apply GammaHat.subgroup
  apply GammaHat.pi
  intro j
  apply GammaHat.perm
  rw [← Nat.card_eq_fintype_card]
  have h : Function.Injective (fun x : v.axes.V j => (⟨j,x⟩ : v.axes.Vectors)) :=
    fun _ _ e => eq_of_heq (Sigma.mk.inj e).2
  exact (Nat.card_le_card_of_injective _ h).trans (Nat.le_add_right _ _)

theorem size : Nat.card v.axes.Vectors ≤ 2^(2*v.z.r) := by
  let _ : ∀ i, Fintype (v.axes.V i) := v.v.P.vectors
  let _ : ∀ i, Finite (v.axes.E i) := v.v.P.fields
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have h (j : v.v.P.I) : Fintype.card (v.axes.V j) ≤ 2^v.z.r := by
    rw [← Nat.card_eq_fintype_card]
    exact (v.axes.vector_size j).trans (Nat.pow_le_pow_right (by decide) (v.v.P.width j))
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,two_mul,pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ 1).trans v.v.P.count)

theorem solvable (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput) :
    Group.IsSolvable (quotient v).ker := by
  let _ := Finite.of_injective _ v.faithful
  let _ : Group.IsSolvable v.passiveMap.range := hs
  have _ := Passive.kernel_solvable v.axes v.z.t
    (Passive.absolute v.axes v.z.t v.passiveMap gap)
  rw [quotient,MonoidHom.ker_rangeRestrict]
  apply Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective
    (show (projection v).ker ≤ v.axes.kernel from ?_))
  intro g hg
  rw [Named.kernel,Subgroup.mem_iInf]
  intro i
  rw [Subgroup.mem_iInf]
  intro _
  exact MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp hg) i)

end MatrixImage

end Node

end GI.LogSquared.FrameRAM
end
