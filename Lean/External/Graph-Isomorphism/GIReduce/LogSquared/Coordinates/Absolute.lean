module

public import GIReduce.LogSquared.Coordinates.Rescale
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

@[expose] public section

/-!
# Absolute simplicity from the native span of endomorphisms
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

open TensorProduct

variable {K T J : Type} [Field K] [Algebra E K] [Group T] [Group J]
    [FiniteDimensional E V]

theorem absolute_of_span (Q : ProjectiveRight E J V) (f : T →* J)
    (hf : Submodule.span E (Set.range fun t => (Q.act (f t)).toLinearMap) = ⊤) :
    Absolute K Q f := by
  intro U hn hu
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hne
  let j := TensorProduct.isBaseChange E V K
  have he (t : T) : j.endHom (Q.act (f t)).toLinearMap =
      ((Q.act (f t)).baseChange E K V V).toLinearMap := by
    apply j.algHom_ext
    intro v
    rw [j.endHom_comp_apply]
    rfl
  have hb : Submodule.span E (Set.range fun t => (Q.act (f t)).toLinearMap) ≤
      ((U.comap (LinearMap.applyₗ x)).restrictScalars E).comap j.endHom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change j.endHom (Q.act (f t)).toLinearMap x ∈ U
    rw [he]
    exact hu t x hx
  rw [hf] at hb
  have ha (g : Module.End K (K ⊗[E] V)) : g x ∈ U := by
    induction g using j.end.inductionOn with
    | add _ _ hg hh => exact U.add_mem hg hh
    | smul c _ hg => exact U.smul_mem c hg
    | tmul g => exact hb (Submodule.mem_top (x := g))
  apply top_unique
  intro y _
  simpa only [LinearMap.smulRight_apply,hl,one_smul] using ha (l.smulRight y)

omit [FiniteDimensional E V] in
theorem span_realized {R : ProjectiveRight E T V} {Q : ProjectiveRight E J V}
    (h : Realized R Q) (hf : Submodule.span E (Set.range fun t => (R.act t).toLinearMap) = ⊤) :
    Submodule.span E (Set.range fun g => (Q.act g).toLinearMap) = ⊤ := by
  apply top_unique
  rw [← hf]
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  obtain ⟨g,c,hc⟩ := h t
  have he : (R.act t).toLinearMap = (c : E) • (Q.act g).toLinearMap := LinearMap.ext hc
  change (R.act t).toLinearMap ∈ Submodule.span E (Set.range fun g => (Q.act g).toLinearMap)
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)

theorem absolute_of_realized {R : ProjectiveRight E T V} {Q : ProjectiveRight E J V}
    (f : T →* J) (h : Realized R (Q.comap f))
    (hf : Submodule.span E (Set.range fun t => (R.act t).toLinearMap) = ⊤) :
    Absolute K Q f :=
  absolute_of_span Q f (span_realized h hf)

end GI.LogSquared.Coordinates

