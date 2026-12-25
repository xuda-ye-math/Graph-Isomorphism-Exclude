module

public import GIReduce.Vector.Affine.Principal.Conjugation
public import GIReduce.Vector.Affine.Principal.PerfectDegree
public import GIReduce.Vector.Affine.Principal.LayerMap

@[expose] public section

/-!
# Faithful layer quotient for a perfect section

The kernel on the matrix algebra is exactly the kernel of the induced
wreath coordinates. Any faithful representation of the automorphism group
of one simple factor can therefore be used.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace PerfectLayer

open Subgroup

variable {K : N.NormalNode} (u : N.PerfectLayer K)

open Equiv
open scoped commutatorElement

theorem quotient_central (g : N.G) :
    g ∈ (N.action.layerAction u.U).ker ↔
      ∀ a ∈ u.U, u.quotient a * u.quotient g = u.quotient g * u.quotient a := by
  rw [N.action.layerAction_left]
  constructor
  · intro h a ha
    have hm : ⁅a,g⁆ ∈ u.U :=
      by
        rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc g]
        exact u.U.mul_mem ha (Subgroup.Normal.conj_mem _ (u.U.inv_mem ha) g)
    have he : N.action.left ⁅a,g⁆ = 1 := by
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact (h _ ha).symm
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement,u.quotient_iff _ hm,
      N.action.central_iff,he]
    exact fun _ => by rw [one_mul,mul_one]
  · intro h
    have : Group.IsPerfect (u.U.map u.quotient) := u.w.perfect
    exact Slots.perfect_commutes N.action.left u.quotient u.U g u.scalar_lower
      (fun a ha => (h a ha).symm)

variable [DecidableEq P] (i : u.Index)

theorem kernel {L : Type} [Group L] (f : MulAut (u.w.image i) →* L)
    (hf : Function.Injective f) :
    (u.w.coordinates i f).ker = (N.action.layerAction u.U).ker := by
  ext g
  exact (u.w.coordinates_kernel i f hf g).trans (u.quotient_central g).symm

def represent {n : ℕ} (f : MulAut (u.w.image i) →* Perm (Fin n))
    (hf : Function.Injective f) : N.LayerMap u.U where
  size := u.w.points.length + u.w.points.length * n
  map := (Wreath.numbered _ (MonoidHom.id _)).comp (u.w.coordinates i f)
  exact := by
    erw [MonoidHom.ker_comp_of_injective _ _ (Wreath.numbered_injective _ _ Function.injective_id)]
    exact u.kernel i f hf

theorem index_le :
    (N.action.layerAction u.U).ker.index ≤
      Nat.card (MulAut (u.w.image i)) ^ u.w.points.length * u.w.points.length.factorial := by
  have h : Nat.card (Wreath (MulAut (u.w.image i)) u.w.Row) =
      Nat.card (MulAut (u.w.image i)) ^ u.w.points.length * u.w.points.length.factorial := by
    rw [Wreath.card,Nat.card_fin]
  erw [← u.kernel i (MonoidHom.id _) Function.injective_id,Subgroup.index_ker,← h]
  exact Subgroup.card_le_card_group _

end PerfectLayer
end GI.Vector.Affine.Frame
