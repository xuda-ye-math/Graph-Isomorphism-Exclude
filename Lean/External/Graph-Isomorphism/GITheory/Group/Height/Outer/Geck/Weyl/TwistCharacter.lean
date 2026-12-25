module

public import GITheory.Group.Height.Outer.Geck.Weyl.Twist

@[expose] public section

/-!
# Transport of diagonal characters and coefficient readouts

The character of a transported diagonal element on the transported
root is the field image of the original character. The same covariance
holds for the pivot of an arbitrary group element in the transported
frame.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : K ≃+* K)

def twistDiagonal : diagonal b K →* diagonal b K where
  toFun d := ⟨(D.twist τ ⟨d.val,monomial_le b K d.property.1⟩).val,
    twist_diagonal D τ d.property⟩
  map_one' := Subtype.ext (congrArg (fun x : group b K => x.val) (map_one (D.twist τ)))
  map_mul' g h := Subtype.ext (congrArg (fun x : group b K => x.val) (map_mul (D.twist τ)
    ⟨g.val,monomial_le b K g.property.1⟩ ⟨h.val,monomial_le b K h.property.1⟩))

theorem twist_diagonalCharacter (d : diagonal b K) (i : ι) :
    diagonalCharacter b K (D.root i) (twistDiagonal D τ d) =
      Units.map τ.toMonoidHom (diagonalCharacter b K i d) := by
  apply Units.ext
  exact twist_matrix D τ ⟨d.val,monomial_le b K d.property.1⟩ i i

theorem twist_rootCharacter (d : diagonal b K) (i : ι) :
    rootCharacter b K (D.root i) (twistDiagonal D τ d) =
      Units.map τ.toMonoidHom (rootCharacter b K i d) := by
  rw [rootCharacter,rootCharacter,MonoidHom.inv_apply,MonoidHom.inv_apply,D.reflect,twist_diagonalCharacter,
    map_inv]

theorem fixed_rootCharacter (d : diagonal b K) (hd : twistDiagonal D τ d = d) (i : ι) :
    rootCharacter b K (D.root i) d =
      Units.map τ.toMonoidHom (rootCharacter b K i d) := by
  simpa only [hd] using twist_rootCharacter D τ d i

theorem twist_read (C : Frame b K j) (g : group b K) :
    (C.twisted D τ).read (D.twist τ g).val = τ (C.read g.val) := by
  let u : group b K := ⟨C.g.val,monomial_le b K C.g.property⟩
  have he (a : group b K) (i : b.support) (k : ι) :
      matrix (D.twist τ a).val (.inl (D.base i)) (.inr (D.root k)) =
        τ (matrix a.val (.inl i) (.inr k)) := by
    rw [matrix_apply,matrix_apply,← action_single D τ]
    change (D.twistHom τ a).val (D.action τ (Pi.single (.inr k) 1)) (.inl (D.base i)) = _
    rw [← D.twist_spec,D.action_left]
  have h := he (u⁻¹ * g * u) C.i (source C.i (!C.minus))
  rw [map_mul,map_mul,map_inv,← twist_source] at h
  rw [Frame.read,Frame.read,Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_ne (by simp),
    Matrix.one_apply_ne (by simp),sub_zero,sub_zero]
  exact h

end GI.Geck.Bruhat
end
