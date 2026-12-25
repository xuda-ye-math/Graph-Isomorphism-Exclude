module

public import GIReduce.LogSquared.Positions.TreeCutSpaces

@[expose] public section

/-!
# The quotient, intersection and difference dimensions at a proper cut
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (U : Blocks.Sections.Cover F F G V) {B X Y : Submodule F V} (hb : U.Stable B)

variable [FiniteDimensional F V]

theorem rank_split (X B : Submodule F V) :
    finrank F (X.map B.mkQ) + finrank F (X ⊓ B : Submodule F V) = finrank F X := by
  have h := (B.mkQ.domRestrict X).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ] at h
  have he : B.comap X.subtype = (X ⊓ B).submoduleOf X := by
    ext x
    exact ⟨fun hx => ⟨x.property,hx⟩,fun hx => hx.2⟩
  rwa [he,inner_dim F inf_le_left] at h

omit [FiniteDimensional F V] in
theorem slice_rank (X B : Submodule F V) :
    finrank F (slice X B) = finrank F (X ⊓ B : Submodule F V) :=
  inner_dim F inf_le_right

theorem section_rank {C : Submodule F V} (hc : C ≤ B) :
    finrank F (Differences hc) =
      finrank F (V ⧸ B) * (finrank F B - finrank F C) := by
  have h := rank_split B C
  rw [inf_eq_right.mpr hc] at h
  have e : finrank F (project hc).ker = finrank F B - finrank F C := by
    rw [project_kernel]
    exact Nat.eq_sub_of_add_eq h
  exact (finrank_linearMap F F (V ⧸ B) (project hc).ker).trans (congrArg _ e)

theorem proper_dimensions (h₀ : B ≠ ⊥) (h₁ : B ≠ ⊤) :
    finrank F (V ⧸ B) < finrank F V ∧ finrank F B < finrank F V := by
  have := Submodule.nontrivial_iff_ne_bot.mpr h₀
  have hb' : 0 < finrank F B := finrank_pos
  exact ⟨by have := B.finrank_quotient_add_finrank; omega, B.finrank_lt h₁⟩

omit [FiniteDimensional F V] in
theorem inside_meet (X B : Submodule F V) :
    (X.submoduleOf (X ⊔ B) ⊓ B.submoduleOf (X ⊔ B)) = (X ⊓ B).submoduleOf (X ⊔ B) :=
  rfl

theorem sum_dimension (X B : Submodule F V) :
    finrank F (↥(X ⊔ B) ⧸ B.submoduleOf (X ⊔ B)) = finrank F (X.map B.mkQ) := by
  have h := (B.submoduleOf (X ⊔ B)).finrank_quotient_add_finrank
  rw [inner_dim F le_sup_right] at h
  have := X.finrank_sup_add_finrank_inf_eq B
  have := rank_split X B
  omega

end Cut

end Mixed
end GI.LogSquared.Positions
end

