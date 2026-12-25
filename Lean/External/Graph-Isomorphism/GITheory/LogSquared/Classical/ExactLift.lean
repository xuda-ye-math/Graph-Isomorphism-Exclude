module

public import GITheory.LogSquared.Classical.Correction
public import GITheory.LogSquared.Classical.Geometry
public import GITheory.LogSquared.Classical.Pullback

@[expose] public section

/-!
# Exact projective lifts over the original representation field
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open GI.FiniteAlgebra Natural

variable {K J V : Type*} [Field K] [Group J] [AddCommGroup V] [Module K V]
    (M : ProjectiveRight K J V) (π : G →* J)

def extension : Extension G (Natural.pullback M π) where
  π := forget M π
  kernel := central M π
  lift g := ⟨(g,M.act (π g)⁻¹),⟨1,fun x => by simp⟩⟩
  over _ := rfl

def linearPart : Natural.pullback M π →* (V ≃ₗ[K] V) :=
  (MonoidHom.snd _ _).comp (Natural.pullback M π).subtype

theorem Heads.exact_lift [Finite F] [Finite W] (B : Heads Q G)
    (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ Module.finrank F W) :
    ∃ L : Multiplicative W →* (V ≃ₗ[K] V),
      (∀ v, Align M π (B.Y v) (L (ofAdd v))) ∧
      ∀ (h : omegaGroup Q) (a : V ≃ₗ[K] V), Align M π (B.H h) a →
        ∀ v, MulAut.conj a (L (ofAdd v)) = L (ofAdd (h.val v)) := by
  obtain ⟨P⟩ := plane (GI.Height.OuterBudget.Quad.Levi.radical hq) (by omega)
  let D := extension M π
  let f : Multiplicative W →* Natural.pullback M π := {
    toFun := fun v => B.corrected D P (toAdd v)
    map_one' := by
      have hm := B.corrected_add D (chart P hq hd) 0 0
      rw [zero_add] at hm
      exact (mul_left_cancel ((mul_one _).trans hm)).symm
    map_mul' := fun v w => B.corrected_add D (chart P hq hd) (toAdd v) (toAdd w) }
  refine ⟨(linearPart M π).comp f,fun v => ?_,fun h a ha v => ?_⟩
  · have he : (f (ofAdd v)).val.1 = B.Y v := B.over D P v
    rw [← he]
    exact (f (ofAdd v)).property
  let b : Natural.pullback M π := ⟨(B.H h,a),ha⟩
  have he := congrArg (linearPart M π) (B.equivariant D P h b rfl v)
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv] at he
  exact he

end GI.LogSquared.Classical.Polar
