module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Optional

@[expose] public section

/-!
# Comparing optional projections with the concrete quotients

Equal kernels give canonical isomorphisms on the images of two
surjections. These maps identify the uniform four-copy slots with
the alternating quotients and the uncompressed slots with the
original fourth tensor.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.Vector.Affine.Frame

variable {F U : Type} [Field F] [AddCommGroup U] [Module F U]

namespace Pieces

variable (A B : Pieces F U) {i : A.I} {j : B.I}
    (h : ∀ v, A.q i v = 0 ↔ B.q j v = 0)

def compare (h : ∀ v, A.q i v = 0 ↔ B.q j v = 0) : A.W i ≃ₗ[F] B.W j where
  toLinearMap := A.transition B (LinearEquiv.refl F U) i j
  invFun := B.transition A (LinearEquiv.refl F U) j i
  left_inv w := by
    obtain ⟨v,rfl⟩ := A.onto i w
    change B.transition A _ j i (A.transition B _ i j (A.q i v)) = _
    rw [A.transition_eq B _ (fun v => (h v).mp),B.transition_eq A _ (fun v => (h v).mpr)]
    rfl
  right_inv w := by
    obtain ⟨v,rfl⟩ := B.onto j w
    change A.transition B _ i j (B.transition A _ j i (B.q j v)) = _
    rw [B.transition_eq A _ (fun v => (h v).mpr),A.transition_eq B _ (fun v => (h v).mp)]
    rfl

theorem compare_eq (v : U) : A.compare B h (A.q i v) = B.q j v :=
  A.transition_eq B (LinearEquiv.refl _ _) (fun v => (h v).mp) v

theorem fourth_refl (x : FourthPower.Space F U) :
    fourth F (LinearEquiv.refl F U) x = x := by
  simp [fourth]

theorem same_four {a : Fin 4 → A.I} {b : Fin 4 → B.I}
    (he : ∀ j v, A.q (a j) v = 0 ↔ B.q (b j) v = 0) (v : FourthPower.Space F U) :
    A.four.q a v = 0 ↔ B.four.q b v = 0 := by
  constructor
  · intro hv
    have h := A.four_carry B (.refl F U) a b (fun j w => (he j w).mp) v hv
    rwa [fourth_refl] at h
  intro hv
  have h := B.four_carry A (.refl F U) b a (fun j w => (he j w).mpr) v hv
  rwa [fourth_refl] at h

end Pieces

namespace Optional

variable {P : Prop} {S : P → Alternating.Slot F U}
    (D : Optional P S) (h : P) (a : Fin 4 → D.pieces.I)

abbrev selected := fun j => D.read h (a j)

def fourEquiv : D.pieces.four.W a ≃ₗ[F] (S h).pieces.four.W (D.selected h a) :=
  D.pieces.four.compare (S h).pieces.four
    (D.pieces.same_four (S h).pieces (fun j => D.yes h (a j)))

theorem fourEquiv_eq (v : FourthPower.Space F U) :
    D.fourEquiv h a (D.pieces.four.q a v) = (S h).pieces.four.q (D.selected h a) v :=
  Pieces.compare_eq _ _ _ v

theorem no_four (hn : ¬P) (v : FourthPower.Space F U) :
    D.pieces.four.q a v = 0 ↔ v = 0 := by
  have he (w : U) (j : Fin 4) :
      D.pieces.q (a j) w = 0 ↔ (identityPieces F U).q () w = 0 := D.no hn _ _
  rw [D.pieces.same_four (identityPieces F U) (b := fun _ => ()) (fun j w => he w j),
    Pieces.four_apply,Pieces.project]
  change PiTensorProduct.map (fun _ : Fin 4 => (LinearMap.id : U →ₗ[F] U))
    (fourPositions F U v) = 0 ↔ v = 0
  rw [PiTensorProduct.map_id,LinearMap.id_apply,map_eq_zero_iff _ (fourPositions F U).injective]

def uncompressed (hn : ¬P) : D.pieces.four.W a ≃ₗ[F] FourthPower.Space F U :=
  D.pieces.four.compare (identityPieces F _) (j := ()) (D.no_four a hn)

theorem uncompressed_eq (hn : ¬P) (v : FourthPower.Space F U) :
    D.uncompressed a hn (D.pieces.four.q a v) = v :=
  Pieces.compare_eq _ (identityPieces F _) (j := ()) (D.no_four a hn) v

end Optional
end GI.Vector.Coordinates
