module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Transition

@[expose] public section

/-!
# A tensor coordinate scheme

Labels are independent choices of a quotient at every slot. The
input transport condition is the image of one kernel in another,
for every slot and group element. All quotient isomorphisms follow
from it.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition

open GI.FiniteAlgebra Module PiTensorProduct
open scoped TensorProduct

variable {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : LinearRight F G U} (D : Decomposition ρ)

structure Scheme where
  pieces : ∀ x, Pieces F (D.V x)
  labels : RightAction G (Pieces.Label pieces)
  carry : ∀ a g x v, (pieces (D.motion.π g x)).q (a (D.motion.π g x)) v = 0 →
    (pieces x).q ((labels.act a g) x) (D.motion.lift g x v) = 0

namespace Scheme

variable {D} (S : D.Scheme) {a b : Pieces.Label S.pieces} {g : G}
    (hg : S.labels.act a g = b)

abbrev Slot (a : Pieces.Label S.pieces) (x : D.X) := (S.pieces x).W (a x)

abbrev entry (g : G) (a b : Pieces.Label S.pieces) (x : D.X) :
    S.Slot a (D.motion.π g x) →ₗ[F] S.Slot b x :=
  (S.pieces _).transition (S.pieces x) (D.motion.lift g x) _ _

include hg in
theorem entry_eq (x : D.X) (v : D.V (D.motion.π g x)) :
    S.entry g a b x ((S.pieces _).q (a _) v) =
      (S.pieces x).q (b x) (D.motion.lift g x v) := by
  subst b
  exact Pieces.transition_eq _ _ _ (S.carry a g x) v

include hg in
theorem entry_onto (x : D.X) : Function.Surjective (S.entry g a b x) := by
  subst b
  exact Pieces.transition_onto _ _ _ (S.carry a g x)

include hg in
theorem entry_le (x : D.X) :
    finrank F (S.Slot b x) ≤ finrank F (S.Slot a (D.motion.π g x)) :=
  LinearMap.finrank_le_finrank_of_surjective (S.entry_onto hg x)

include hg in
theorem entry_dim (x : D.X) :
    finrank F (S.Slot a (D.motion.π g x)) = finrank F (S.Slot b x) := by
  refine le_antisymm ?_ (S.entry_le hg x)
  have h := S.entry_le ((S.labels.act_eq_iff _ _ _).mp hg) (D.motion.π g x)
  rw [map_inv,show (D.motion.π g)⁻¹ (D.motion.π g x) = x from
    (D.motion.π g).symm_apply_apply x] at h
  exact h

def localMap (g : G) (hg : S.labels.act a g = b) (x : D.X) :
    S.Slot a (D.motion.π g x) ≃ₗ[F] S.Slot b x :=
  LinearEquiv.ofBijective (S.entry g a b x)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (S.entry_dim hg x)).mpr (S.entry_onto hg x),S.entry_onto hg x⟩

theorem localMap_eq (x : D.X) (v : D.V (D.motion.π g x)) :
    S.localMap g hg x ((S.pieces _).q (a _) v) =
      (S.pieces x).q (b x) (D.motion.lift g x v) :=
  S.entry_eq hg x v

def map (g : G) (hg : S.labels.act a g = b) :
    Pieces.Output S.pieces a ≃ₗ[F] Pieces.Output S.pieces b :=
  (reindex F (S.Slot a) (D.motion.π g).symm).trans
    (PiTensorProduct.congr (S.localMap g hg))

theorem map_pure (v : ∀ x, S.Slot a x) :
    S.map g hg (tprod F v) = tprod F (fun x => S.localMap g hg x (v (D.motion.π g x))) := by
  rw [map,LinearEquiv.trans_apply,reindex_tprod,congr_tprod]
  rfl

theorem map_project (v : ⨂[F] x, D.V x) :
    S.map g hg (Pieces.project S.pieces a v) =
      Pieces.project S.pieces b (D.motion.operator g v) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul,map_smul,map_smul,map_smul,Pieces.project_pure,
      D.motion.pure,Pieces.project_pure,S.map_pure]
    simp only [S.localMap_eq,TensorMotion.move]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

end Scheme
end GI.Vector.Coordinates.Decomposition
