module

public import GIReduce.Bound.LogSquared.Wide.Return

@[expose] public section

/-!
# Restoring the original kernel

Only equality of kernels is required. Neither the comparison of
covers nor the map of the original group has to be surjective.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Change
open GI.Faithful
variable {G Y Z L : Type} [Group G] [Group Y] [Group Z] [Group L]
    (θ : G →* Y) (π : Y →* Z) (ks : List Y) (hk : listGroup ks = π.ker)
    (a b : GeneratorCoset G)

variable (μ : G →* L) (he : μ.ker = (π.comp θ).ker)

include he in
theorem same (x y : G) : μ x = μ y ↔ (π.comp θ) x = (π.comp θ) y := by
  have h := show x*y⁻¹ ∈ μ.ker ↔ x*y⁻¹ ∈ (π.comp θ).ker by rw [he]
  simpa only [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] using h

include he in
theorem intersect :
    μ '' (a.solutions ∩ (π.comp θ) ⁻¹' ((π.comp θ) '' b.solutions)) =
      (a.project μ).solutions ∩ (b.project μ).solutions := by
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct]
  ext t
  constructor
  · rintro ⟨g,⟨hg,x,hx,h⟩,rfl⟩
    exact ⟨⟨g,hg,rfl⟩,x,hx,(same θ π μ he x g).mpr h⟩
  rintro ⟨⟨g,hg,rfl⟩,x,hx,h⟩
  exact ⟨g,⟨hg,x,hx,(same θ π μ he x g).mp h⟩,rfl⟩

variable (rels : List G) (hr : listGroup rels = μ.ker)
    {m n : ℕ} (u : G →* Perm m) (v : Y →* Perm n)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (z : Option (GeneratorCoset Y))

def restore := (back θ ks a u v hu hv z).map (close rels)

include hk hr he in
theorem restore_exact
    (hz : (GeneratorCoset.interpret z).solutions =
      (send θ ks a).solutions ∩ (send θ ks b).solutions) :
    (GeneratorCoset.interpret (restore θ ks a rels u v hu hv z)).solutions =
      μ ⁻¹' ((a.project μ).solutions ∩ (b.project μ).solutions) := by
  rw [restore,← intersect θ π a b μ he,← back_exact θ π ks hk a b u v hu hv z hz]
  cases back θ ks a u v hu hv z with
  | none => simp [GeneratorCoset.interpret,CosetAnswer.solutions]
  | some x => exact close_set μ rels hr x

end GI.LogSquared.Wide.Change
