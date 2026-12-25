module

public import GIReduce.LogSquared.Positions.TreeCutGradeBridge

@[expose] public section

/-!
# Derive orbit composition from the actual group of corrected transformations
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
variable (A : Strip F G V W) (u : G → (R →ₗ[F] V))
variable (a : G → (End F R)ˣ) (d : G → (W →ₗ[F] R))
    (m n : Arrays F R W V)
variable {H : Type} [Group H] (π : H →* G) (σ : G → H)
    (hσ : Function.RightInverse σ π) (T : RightAction H (Arrays F R W V))
    (rep : ∀ b g, T.act b (σ g) = rawMove A u a d b g)
    (kernel : ∀ b c, c ∈ pureOrbit b ↔ ∃ h ∈ π.ker, T.act b h = c)

include hσ rep kernel in
theorem component_image (g : G) :
    g ∈ rawLabels A u a d m n ↔ ∃ h : H, π h = g ∧ T.act m h = n := by
  change n ∈ pureOrbit (rawMove A u a d m g) ↔ _
  rw [← rep,kernel]
  constructor
  · rintro ⟨h,hh,he⟩
    exact ⟨σ g*h,by rw [map_mul,hσ g,MonoidHom.mem_ker.mp hh,mul_one],
      (T.act_mul _ _ _).trans he⟩
  rintro ⟨h,rfl,he⟩
  refine ⟨(σ (π h))⁻¹*h,MonoidHom.mem_ker.mpr ?_,?_⟩
  · rw [map_mul,map_inv,hσ (π h),inv_mul_cancel]
  rw [← T.act_mul,mul_inv_cancel_left,he]

include hσ rep kernel in
theorem image_laws : RawLaws A u a d where
  one b := (component_image A u a d b b π σ hσ T rep kernel 1).mpr
    ⟨1,map_one _,T.act_one b⟩
  mul := by
    intro b c t g h hg hh
    obtain ⟨v,rfl,ev⟩ := (component_image A u a d b c π σ hσ T rep kernel g).mp hg
    obtain ⟨w,rfl,ew⟩ := (component_image A u a d c t π σ hσ T rep kernel h).mp hh
    exact (component_image A u a d b t π σ hσ T rep kernel _).mpr
      ⟨v*w,map_mul _ _ _,by rw [T.act_mul,ev,ew]⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

