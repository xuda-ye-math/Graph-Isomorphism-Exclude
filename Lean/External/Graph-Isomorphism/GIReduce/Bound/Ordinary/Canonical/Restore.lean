module

public import GIReduce.Bound.Ordinary.Canonical.Whole

@[expose] public section

/-!
# Exact restoration of the original ordinary frame

An exact register supplies the original frame after installation. This
equality also transports data depending on the chosen representatives.
-/

namespace GI.Faithful.Ordinary

variable {d : ℕ} {j : Internal d}

namespace Frame

variable (F : Frame j)

theorem install_eq_of_lift (R : F.Register) (h : ∀ i k, R.lift i k = F.lift i k) :
    F.install R = F := by
  cases F
  unfold install
  congr 1
  exact funext fun i => funext (h i)

theorem install_eq_of_project_injective (R : F.Register) (hi : Function.Injective F.project) :
    F.install R = F :=
  F.install_eq_of_lift R fun i k => hi (R.congruent i k)

theorem normalized_eq_of_hom (u : Fin F.m → F.kernel →* F.kernel)
    (h : ∀ i k, F.lift i k = u i k) : F.normalized = F :=
  F.install_eq_of_lift F.register fun i => F.register_lift_eq_of_hom i (u i) (h i)

end Frame

theorem whole_normalized (j : Internal d) : (whole j).normalized = whole j :=
  (whole j).install_eq_of_lift (whole j).register (whole_register_lift j)

end GI.Faithful.Ordinary
