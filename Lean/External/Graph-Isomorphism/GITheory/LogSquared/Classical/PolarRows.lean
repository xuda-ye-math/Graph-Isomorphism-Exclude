module

public import GITheory.LogSquared.Classical.PolarSchedule

@[expose] public section

/-!
# Preparation of all ambient projectors without adapting the flag
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.FiniteAlgebra Natural
variable [Finite F] [Finite W]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [DecidableEq F]
    (l : Dual (ZMod p) F) (r : List (F × F))
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

noncomputable section
section
variable {V : Type u} [AddCommGroup V] [Module F V] [Finite V] {R : QuadraticForm F V}
    (A : Frame Q R)

def batch (hc : Counted A) (hq : Q.polarBilin.Nondegenerate)
    (hr : R.polarBilin.Nondegenerate) (hm : 20 ≤ finrank F W) (D : Plane R)
    (ρ : ProjectiveRight K (omegaGroup Q) M) : List (Module.End K M) :=
  let _ := Fintype.ofFinite V
  let _ := Module.compHom V (algebraMap (ZMod p) F)
  let _ : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  tests ρ (A.heads hq (le_trans (by decide : 7 ≤ 20) hm)) D (chart D hr (by have := hc.dim; omega)) l r

end

def Schedule.rows (S : Schedule F Q) (ρ : ProjectiveRight K (omegaGroup Q) M) :
    List (List (Module.End K M)) := by
  induction S with
  | last => exact []
  | next B c h t m d _ ih => exact batch l r B c h t m d ρ :: ih (ρ.comap (B.H.comp (extend d)))

section
variable {V : Type u} [AddCommGroup V] [Module F V] [Finite V] {R : QuadraticForm F V}
    (A : Frame Q R) (hc : Counted A) (hq : Q.polarBilin.Nondegenerate)
    (hr : R.polarBilin.Nondegenerate) (hm : 20 ≤ finrank F W) (D : Plane R)
    (ρ : ProjectiveRight K (omegaGroup Q) M)

theorem rows_next (tail : Schedule F D.tail) :
    (Schedule.next A hc hq hr hm D tail).rows l r ρ =
      batch l r A hc hq hr hm D ρ :: tail.rows l r (ρ.comap (A.H.comp (extend D))) := rfl

end

variable (ρ : ProjectiveRight K (omegaGroup Q) M)
theorem Schedule.shape (S : Schedule F Q) :
    8 * (S.rows l r ρ).length ≤ finrank F W ∧
    ∀ row ∈ S.rows l r ρ, row.length = r.length := by
  induction S with
  | last => simp [rows]
  | next B c h t m d tail ih =>
    obtain ⟨hn,he⟩ := ih (ρ.comap (B.H.comp (extend d)))
    rw [rows_next,List.length_cons]
    constructor
    · have := c.dim
      have := d.dimension
      omega
    intro row hrow
    rcases List.mem_cons.mp hrow with rfl|hle
    · simp only [batch,tests,List.length_map]
    exact he row hle

end

end GI.LogSquared.Classical.Polar
