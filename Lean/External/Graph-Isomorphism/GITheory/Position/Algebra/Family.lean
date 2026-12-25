module

public import GITheory.Position.Algebra.Separation

@[expose] public section

/-!
# Separating families of commuting subgroups

A family contains a distinguished group that commutes with the perfect
subgroup. The only requirement on the other members is an orbit test.
The label argument uses actions on the universe of the coefficient ring.
-/

namespace GI.Position

open FiniteAlgebra

universe w

variable {S E : Type*} [Group S] [Group E] {R : Type w} [Ring R]
  {K L : Subgroup S} {tests : Set (Subgroup S)}

def Detects (K : Subgroup S) (tests : Set (Subgroup S)) : Prop :=
  ∀ {Z : Type w} (ρ : RightAction S Z) (z : Z),
    (∀ J ∈ tests, ∀ k ∈ K, ∃ l ∈ J, ρ.act z k = ρ.act z l) → K ≤ ρ.stabilizer z

variable [Finite R] [Group.IsPerfect K]

namespace LiftCover

omit [Group.IsPerfect K] in
theorem fixes_of_detects (M : LiftCover E S R) (h : Detects.{w} K tests)
    (hp : ∀ J ∈ tests, ∀ g : E, M.q g ∈ K → M.act g ∈ M.span J) :
    ∀ g : E, M.q g ∈ K → FixesLabels (M.auto g) := by
  obtain ⟨ρ,hρ⟩ := M.action
  have fix (b : Label M.B) : K ≤ ρ.stabilizer b := by
    apply h ρ b
    intro J hj k hk
    obtain ⟨g,rfl⟩ := M.onto k
    exact M.label_orbit ρ hρ b (hp J hj g hk)
  intro g hg
  apply (fixesLabels_iff _).mpr
  intro b
  have h1 : ρ.act b (M.q g⁻¹) = b := fix b (by rw [map_inv]; exact K.inv_mem hg)
  have he := hρ b g⁻¹
  rw [inv_inv, h1] at he
  exact he.symm

theorem separate_family (M : LiftCover E S R) (h : Detects.{w} K tests) (hl : L ∈ tests)
    (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l)
    (hp : ∀ J ∈ tests, ∀ g : E, M.q g ∈ K → M.act g ∈ M.span J) :
    ∀ g, M.q g ∈ K → M.act g ∈ M.B := by
  let : Finite M.Reduced := Finite.of_surjective M.π Ideal.Quotient.mk_surjective
  let := M.reduce_semisimple
  have hr : ∀ J ∈ tests, ∀ g : E, M.reduce.q g ∈ K → M.reduce.act g ∈ M.reduce.span J :=
    fun J hj g hg => M.reduce_mem (hp J hj g hg)
  obtain ⟨H,hH,hh⟩ := M.reduce.kills (M.reduce.center_onto
    (M.reduce.fixes_of_detects h hr)) hc (hr L hl)
  have hker : K ≤ M.act.ker.map M.q :=
    M.lift_kernel H hH (fun g hg => (M.reduced_act_iff g).mp (hh hg))
  exact fun _ hg => M.mem_of_kernel (hker hg)

end LiftCover

theorem UnitSection.separate_family [Finite S] (D : UnitSection S R)
    (h : Detects.{w} K tests) (hl : L ∈ tests) (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l)
    (hp : ∀ J ∈ tests, ∀ k ∈ K, (D.s k : R) ∈ D.span J) :
    ∀ k ∈ K, ∃ u : D.Bˣ, (D.s k : R) = ((u : D.B) : R) := by
  have step : ∀ J ∈ tests, ∀ z, D.cover.q z ∈ K → D.cover.act z ∈ D.cover.span J := by
    intro J hj z hz
    obtain ⟨a,ha⟩ := z.property
    change (z.val.2 : R) ∈ _
    rw [← D.span_eq,ha]
    exact D.mul_coeff (hp J hj z.val.1 hz) a
  have hB := D.cover.separate_family h hl hc step
  intro k hk
  have hv : (D.s k : R) ∈ D.B := hB (D.rep k) hk
  have hw : (↑(D.s k)⁻¹ : R) ∈ D.B :=
    hB (D.rep k)⁻¹ (by rw [map_inv]; exact K.inv_mem hk)
  exact ⟨⟨⟨_,hv⟩,⟨_,hw⟩,Subtype.ext (D.s k).mul_inv,Subtype.ext (D.s k).inv_mul⟩,rfl⟩

end GI.Position
