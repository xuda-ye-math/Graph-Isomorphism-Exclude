module

public import GITheory.LogSquared.Positions.RankCopies
public import Mathlib.RingTheory.LittleWedderburn

@[expose] public section

/-!
# The lifted layer inside the matrix algebra on its multiplicity space
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open Module
open scoped GI.Linear
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {M : Subgroup (J ⧸ center J)}

abbrev ring (M : Subgroup (J ⧸ center J)) := Module.End (algebra (fixed M)) V

def operator (M : Subgroup (J ⧸ center J)) : lift M →* ring M where
  toFun a := Linear.Family.linear (action (fixed M)) a.val.val (fun b x =>
    congrArg (fun g : J => g.val x) (mem_centralizer_iff.mp b.property _ a.property))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem operator_injective (M : Subgroup (J ⧸ center J)) : Injective (operator M) :=
  fun _ _ he => Subtype.ext (Subtype.ext (LinearEquiv.ext (fun x => DFunLike.congr_fun he x)))

variable [M.Normal] [Group.IsPerfect J] [Finite V] (hj : Linear.Primitive J)

include hj in
theorem separate (u v : lift M) (hu : u ∈ center (lift M)) (hv : v ∈ center (lift M))
    (hne : u ≠ v) (x : ring M) (h : operator M u * x = operator M v * x) : x = 0 := by
  rw [← center_lift hj,read_ker] at hu hv
  apply LinearMap.ext
  intro y
  by_contra hn
  have he := Linear.Scalar.evaluate (center J) hj (x := x y) hn
    (a₁ := ⟨u.val,hu⟩) (a₂ := ⟨v.val,hv⟩) (DFunLike.congr_fun h y)
  exact hne (Subtype.ext (congrArg (fun a : center J => a.val) he))

private theorem square (D : Type) [Field D] (m : ℕ) :
    finrank D (Matrix (Fin m) (Fin m) D) = m^2 := by
  simp only [finrank_matrix,Fintype.card_fin,finrank_self,mul_one,pow_two]

set_option maxHeartbeats 650000 in
include hj in
theorem matrix_bound (hn : MinimalNormal M) {m : ℕ} (hm : 2 ≤ m)
    (S : Submodule (algebra (fixed M)) V) [IsSimpleModule (algebra (fixed M)) S]
    (e : V ≃ₗ[algebra (fixed M)] (Fin m → S)) : Narrow M m := by
  classical
  let D := Module.End (algebra (fixed M)) S
  let _ : Finite D := Finite.of_injective (fun f : D => (f : S → S))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let _ : DivisionRing D := Module.End.instDivisionRing (R := ↥(algebra (fixed M))) (M := ↥S)
  let _ : Field D := littleWedderburn D
  let A := Matrix (Fin m) (Fin m) D
  let W : ring M ≃+* A :=
    e.conjRingEquiv.trans (endVecRingEquivMatrixEnd (Fin m) (algebra (fixed M)) S)
  have : NeZero m := ⟨by omega⟩
  let _ : Module.Finite D A := Module.Finite.of_finite
  let f : lift M →* A := W.toMonoidHom.comp (operator M)
  refine narrow (R := A) (read M) (onto M) (center_lift hj) D f
    (W.injective.comp (operator_injective M)) ?hsep hn (MulEquiv.refl M) ?hdim
  case hdim => exact square D m
  intro u v hu hv hne x hx
  obtain ⟨y,rfl⟩ := W.surjective x
  change W (operator M u) * W y = W (operator M v) * W y at hx
  rw [← map_mul,← map_mul] at hx
  rw [separate hj u v hu hv hne y (W.injective hx),map_zero]

end RankLayer

end GI.LogSquared.Positions
end

