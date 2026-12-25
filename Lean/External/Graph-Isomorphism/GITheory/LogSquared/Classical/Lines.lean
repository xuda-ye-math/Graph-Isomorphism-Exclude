module

public import GITheory.LogSquared.Classical.Cover
public import GITheory.Group.Linear.Orbit.Transitive
public import GITheory.Algebra.Finite.Projective

@[expose] public section

/-!
# Spanning families for a projective right action

Record actual lines of the orbit, discarding all surplus points
of the vector cover. The inverse in the lift condition converts
left multiplication of linear maps to the given right action.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Submodule

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group J]

structure Family (Q : ProjectiveRight K J V) (n : ℕ) where
  lines : Finset (Submodule K V)
  size : lines.card ≤ n
  rational : ∀ L ∈ lines, ∃ x : V, x ≠ 0 ∧ L = K ∙ x
  closed : ∀ L ∈ lines, ∀ j : J, Q.subspaces.act L j ∈ lines
  spans : sSup (lines : Set (Submodule K V)) = ⊤

variable (Q : ProjectiveRight K J V) (π : G →* J) (ρ : G →* (V ≃ₗ[K] V))

def Lifts : Prop :=
  ∀ (g : G) (y : V), Q.subspaces.act (K ∙ y) (π g)⁻¹ = K ∙ (ρ g y)

theorem representatives (j : J) :
    ∃ (u : J ⧸ π.range) (g : G), j = (π g)⁻¹ * u.out⁻¹ := by
  let u : J ⧸ π.range := ↑(j⁻¹)
  have h : u.out⁻¹ * j⁻¹ ∈ π.range := QuotientGroup.eq.mp (Quotient.out_eq u)
  obtain ⟨g,hg⟩ := h
  exact ⟨u,g,by rw [hg,mul_inv_rev,inv_inv,inv_inv,mul_inv_cancel_right]⟩

variable [Finite J]

theorem outer_cover (hl : Lifts Q π ρ) {x : V} {n : ℕ} (h : Covered (fun g => ρ g x) n) :
    Covered (Q.subspaces.act (K ∙ x)) (π.range.index*n) := by
  let _ := Fintype.ofFinite (J ⧸ π.range)
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  apply h.branch (fun (u : J ⧸ π.range) y => Q.subspaces.act (K ∙ y) u.out⁻¹)
  intro j
  obtain ⟨u,g,rfl⟩ := representatives π j
  exact ⟨u,g,by rw [RightAction.act_mul,hl]⟩

theorem family (hl : Lifts Q π ρ) (hi : GI.Linear.Irreducible ρ)
    {x : V} (hx : x ≠ 0) {n m : ℕ} (h : Covered (fun g => ρ g x) n)
    (hm : π.range.index*n ≤ m) : Nonempty (Family Q m) := by
  classical
  let _ := Fintype.ofFinite J
  let S := Finset.univ.image (Q.subspaces.act (K ∙ x))
  have mem (j : J) : Q.subspaces.act (K ∙ x) j ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨⟨S,?_,?_,?_,?_⟩⟩
  · obtain ⟨T,hT,ht⟩ := outer_cover Q π ρ hl h
    apply le_trans _ (hT.trans hm)
    apply Finset.card_le_card
    intro L hL
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hL
    exact ht j
  · intro L hL
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hL
    refine ⟨Q.act j x,fun he => hx ((Q.act j).injective (he.trans (map_zero _).symm)),?_⟩
    change (K ∙ x).map (Q.act j).toLinearMap = _
    rw [Submodule.map_span,Set.image_singleton]
    rfl
  · intro L hL j
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hL
    rw [← RightAction.act_mul]
    exact mem _
  rw [eq_top_iff,← hi.range.orbit_span hx]
  apply Submodule.span_le.mpr
  rintro y ⟨a,rfl⟩
  obtain ⟨g,hg⟩ := a.property
  have he := mem (π g)⁻¹
  rw [hl,hg] at he
  exact (le_sSup (s := (S : Set (Submodule K V))) he) (Submodule.mem_span_singleton_self _)

end GI.LogSquared.Classical.Natural
