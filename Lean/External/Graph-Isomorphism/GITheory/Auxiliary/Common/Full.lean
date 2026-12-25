module

public import GITheory.Auxiliary.Common.Span

@[expose] public section

/-!
# Initial spans and history compression

The initial common space is generated on either side separately.
Shrinking a history to its own span preserves all members and all
kernel coefficients.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

namespace Supports

variable {R A} (s : R.Supports A)
variable [Finite M]

include s in
theorem full_image [Finite (RowEnd F V)] :
    R.D ≤ ((s.span ⊤).comap R.right).map R.D.val := by
  apply le_trans s.generate.ge
  apply Algebra.adjoin_le
  intro z hz
  have hd : z ∈ R.D := s.generate.le (mem_generated hz.1 hz.2)
  let d : R.D := ⟨z,hd⟩
  refine ⟨d,?_,rfl⟩
  change R.right d ∈ s.span ⊤
  rcases hz with ⟨h|⟨⟨g,u⟩,h⟩,hu⟩
  · exact s.coeff ⊤ ⟨(R.kernel_iff _ _).mpr ⟨d,h,rfl⟩,Algebra.mem_top⟩
  · have hp : (A.matrix (g,u)).val ∈ preserve R.read.range := h.symm ▸ hu
    obtain ⟨p,he⟩ := (s.allowed_iff _).mp hp
    have hm : R.right d = p.val := by
      apply R.faithful
      rw [R.at_x,show d.val = (A.matrix (g,u)).val from h.symm]
      exact he
    rw [hm]
    exact s.unit _ (g := g) ⟨u,he⟩ Algebra.mem_top

theorem initial [Finite (RowEnd F V)] : s.span ⊤ = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨a,rfl⟩ := R.onto z
  obtain ⟨b,hb,he⟩ := s.full_image a.property
  have h : b = a := Subtype.ext he
  subst b
  exact hb

variable (C : Subalgebra F M)

theorem smaller : s.labels (s.span C) = s.labels C := by
  ext p
  rw [s.labels_iff,s.labels_iff]
  exact ⟨fun h => ⟨h.1,s.span_le C h.2⟩,fun h => ⟨h.1,s.unit C h.1 h.2⟩⟩

theorem same_kernel : R.kernel A ⊓ s.span C = R.kernel A ⊓ C :=
  le_antisymm (inf_le_inf_left _ (s.span_le C)) (le_inf inf_le_left (s.coeff C))

theorem idempotent : s.span (s.span C) = s.span C := by
  have he : s.products (s.span C) = s.products C := by
    unfold products
    rw [s.smaller,s.same_kernel]
  change (s.vector (s.span C)).toSubalgebra _ _ = (s.vector C).toSubalgebra _ _
  exact SetLike.ext fun z => by
    change z ∈ Submodule.span F (s.products (s.span C)) ↔ z ∈ Submodule.span F (s.products C)
    rw [he]

end Supports

end Regular

end GI.Auxiliary.Common
