module

public import GIReduce.LogSquared.Positions.TreeCutGradeIsolate

@[expose] public section

/-!
# Use a single corrected lift of a label in all blocks
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K]
variable {H J : Type} [Group H] (π : H →* G) (b : J → Component p G)
    (T : ∀ i, RightAction H (arrayOf (b i)))
variable (hi : Isolates π b T) (σ : G → H) (hσ : Function.RightInverse σ π)
    (rep : ∀ i m g, (T i).act m (σ g) = rawMove (b i).A (b i).u (b i).a (b i).d m g)
    (kernel : ∀ i m n, n ∈ pureOrbit m ↔ ∃ h ∈ π.ker, (T i).act m h = n)
    (r : List J) (hr : ∀ i, i ∈ r)

def jointLabels := {g | ∃ h, π h = g ∧ ∀ i, (T i).act (b i).m h = (b i).n}

include hi hσ rep kernel hr in
theorem joint_components : componentsSet b r = jointLabels π b T := by
  ext g
  constructor
  · intro hg
    let x := fun i => (T i).act (b i).m (σ g)
    let y := fun i => (b i).n
    have hs (i : J) (he : i ∈ r) : ∃ k ∈ π.ker, (T i).act (x i) k = y i := by
      apply (kernel i _ _).mp
      rw [show x i = _ from rep i (b i).m g]
      exact hg i he
    obtain ⟨k,hk,h,_⟩ := combine_pure π b T hi x y r hs
    exact ⟨σ g*k,by rw [map_mul,hσ g,MonoidHom.mem_ker.mp hk,mul_one],
      fun i => ((T i).act_mul _ _ _).trans (h i (hr i))⟩
  rintro ⟨h,rfl,hh⟩ i _
  exact (component_image (b i).A (b i).u (b i).a (b i).d (b i).m (b i).n
    π σ hσ (T i) (rep i) (kernel i) _).mpr ⟨h,rfl,hh i⟩

variable {X : Type} (U : RightAction H X) (read : X → ∀ i, arrayOf (b i))
    (equiv : ∀ x h i, read (U.act x h) i = (T i).act (read x i) h)
    (x y : X) (hx : ∀ i, read x i = (b i).m) (hy : ∀ i, read y i = (b i).n)
    (translations : ∀ v w, read v = read w → ∃ k ∈ π.ker, U.act v k = w)

include equiv hx hy translations in
theorem lift_joint :
    jointLabels π b T = {g | ∃ h, π h = g ∧ U.act x h = y} := by
  ext g
  constructor
  · rintro ⟨h,rfl,hh⟩
    have he : read (U.act x h) = read y := by
      funext i
      rw [equiv,hx,hy,hh]
    obtain ⟨k,hk,ek⟩ := translations _ _ he
    exact ⟨h*k,by rw [map_mul,MonoidHom.mem_ker.mp hk,mul_one],(U.act_mul _ _ _).trans ek⟩
  rintro ⟨h,rfl,he⟩
  exact ⟨h,rfl,fun i => by rw [← hx,← equiv,he,hy]⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

