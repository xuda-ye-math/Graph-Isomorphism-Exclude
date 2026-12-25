module

public import GITheory.LogSquared.Models.Catalogue
public import GITheory.LogSquared.Models.Diagonal

@[expose] public section

/-!
# Linear and symplectic alternatives in the original matrix field
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable [Finite T] [Nontrivial T]

theorem linear (h : Simple.ProjectiveLinear.{0,0} T) : Cheap T ∨ Large T := by
  obtain ⟨n,F,_,_,⟨e⟩⟩ := h
  obtain ⟨p,hp,hk⟩ := quotient e
  by_cases hm : 20 ≤ n+2
  · exact .inr (.linear e (from_linear hm (by omega) p hk.le))
  left
  have ho := (Nat.card_le_card_of_surjective _ hp).trans
    (Nat.card_le_card_of_injective (fun g : SL(n+2,F) => g.val) Subtype.val_injective)
  rw [Matrix.card_matrix,Nat.card_fin] at ho
  apply bounded (by omega : n+2 < 20) ho
  intro d hd
  have he : EmbedsSym d PSL(n+2,F) := by
    obtain ⟨f,hf⟩ := hd
    exact ⟨f.comp e.toMonoidHom, hf.comp e.injective⟩
  exact square_field hd he.projective_field_size

theorem symplectic (h : Simple.ProjectiveSymplectic.{0,0} T) : Cheap T ∨ Large T := by
  obtain ⟨n,F,_,_,⟨e⟩⟩ := h
  obtain ⟨p,hp,hk⟩ := quotient e
  by_cases hm : 20 ≤ 2*(n+1)
  · exact .inr (.symplectic e (from_linear hm le_rfl
      (p.comp diagonalSp) (pull_center p hk.le _ diagonal_injective)))
  left
  have ho := (Nat.card_le_card_of_surjective _ hp).trans
    (Nat.card_le_card_of_injective (fun g : symplecticGroup (Fin (n+1)) F => g.val)
      Subtype.val_injective)
  rw [Matrix.card_matrix, Nat.card_sum, Nat.card_fin, ← two_mul] at ho
  apply bounded (by omega : 2*(n+1) < 20) ho
  intro d hd
  obtain ⟨E,_,_,_,ℓ,_,⟨w⟩⟩ := Symplectic.plane F (n+1)
  have he := LinearRoot.central _ (Symplectic.injective ℓ) (p.comp w.toMonoidHom)
    (central_comp w p hk.le)
  exact square_field hd ((Nat.card_le_card_of_injective _ (algebraMap F E).injective).trans
    (hd.field_size he (by decide)))

end GI.LogSquared.Models

