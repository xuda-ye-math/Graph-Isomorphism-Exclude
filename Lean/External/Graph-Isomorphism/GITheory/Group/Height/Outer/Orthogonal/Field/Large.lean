module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Transport
public import GITheory.Group.Height.Outer.Orthogonal.Field.ScalarField
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Centralizer
public import GITheory.Group.Height.Outer.Orthogonal.Similarity.Final
public import GITheory.Group.Height.Outer.Order.Cone
public import GITheory.Group.LinearRoot.Torus

@[expose] public section

/-!
# Field reconstruction in dimension at least three

A conjugated square scalar centralizes the derived orthogonal group:
pulling back any element of this group gives another linear map. The
centralizer is scalar, and differences of squares generate the field.
Preservation of the affine opposition relation determines the multiplier.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

include hq

theorem large_field (hd : 3 ≤ Module.finrank F Z) (a : pair hr q) :
    ∃ σ : RingAut F, ∀ (c : F) (x : Z),
      coord hr q hk a (c • x) = σ c • coord hr q hk a x := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  let _ : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
  have hs (c : F) : c^2 ∈ scalarField F (coord hr q hk a) := by
    by_cases hc : c = 0
    · simp [hc]
    obtain ⟨L,_,hL⟩ := transport_square hr q hq hk a c hc
    have hcentral (g : Z ≃ₗ[F] Z) (hg : g ∈ ⁅group R,group R⁆) : L * g = g * L := by
      obtain ⟨M,hM⟩ := transport_block hr q hq hk a g hg
      apply LinearEquiv.ext
      intro y
      obtain ⟨x,rfl⟩ := (coord hr q hk a).surjective y
      change L (g _) = g (L _)
      rw [hM,hL,hL,hM,map_smul M]
    obtain ⟨d,_,he⟩ := hr.centralizer hd L hcentral
    exact ⟨d,fun x => (hL x).symm.trans (he _)⟩
  apply field_of_all_scalars
  intro c
  obtain ⟨u,v,h⟩ := GI.LinearRoot.diff_sq c
  rw [← h]
  exact (scalarField F (coord hr q hk a)).sub_mem (hs u) (hs v)

theorem semilinear_isotropic (hd : 3 ≤ Module.finrank F Z)
    (hsize : 16 < Nat.card F ∨ 5 ≤ Module.finrank F Z) (a : pair hr q) :
    ∃ σ : RingAut F, ∃ m : F, m ≠ 0 ∧
      (∀ (c : F) (x : Z), coord hr q hk a (c • x) = σ c • coord hr q hk a x) ∧
      (∀ x, R (coord hr q hk a x) = m * σ (R x)) := by
  obtain ⟨σ,hσ⟩ := large_field hr q hq hk hd a
  obtain ⟨m,hm,he⟩ := similarity hr hsize (isotropic R hd) σ _ hσ (cone hr q hk a)
  exact ⟨σ,m,hm,hσ,he⟩

theorem semilinear_large (hd : 5 ≤ Module.finrank F Z) (a : pair hr q) :
    ∃ σ : RingAut F, ∃ m : F, m ≠ 0 ∧
      (∀ (c : F) (x : Z), coord hr q hk a (c • x) = σ c • coord hr q hk a x) ∧
      (∀ x, R (coord hr q hk a x) = m * σ (R x)) :=
  semilinear_isotropic hr q hq hk (by omega) (.inr hd) a

end GI.Height.OuterBudget.Quad
