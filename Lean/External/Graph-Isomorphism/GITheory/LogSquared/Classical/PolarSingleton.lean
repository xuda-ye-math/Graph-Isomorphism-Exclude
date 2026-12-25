module

public import GITheory.LogSquared.Classical.OutputLines
public import GITheory.LogSquared.Classical.Split

@[expose] public section

/-!
# A single nonzero seed generates all required representatives
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement


variable {G E : Type*} [Group G] [Group E]

open GI.FiniteAlgebra Natural Module Submodule Twist.Data
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq M]
    (ρ : ProjectiveRight K G M) (j : E →* G)

theorem singleton_full (hi : InnerIrreducible ρ j) {x : M} (hx : x ≠ 0)
    {b : ℕ} (hc : Covered (ρ.subspaces.act (K ∙ x)) b)
    {fs : List (Dual K M)} (hf : Spans K fs) {s : List G} (hs : listGroup s = ⊤) :
    FullList ρ b (output ρ fs s b [x]) := by
  classical
  have he : ∀ y ∈ [x], y ≠ 0 ∧ Covered (ρ.subspaces.act (K ∙ y)) b := by
    simpa using And.intro hx hc
  have hall := output_iff ρ hf hs he
  let L := output ρ fs s b [x]
  have hn := joined_ne ρ he fs s
  have closed (U : Submodule K M) (hu : U ∈ Twist.Data.project K L) (g : G) :
      ρ.subspaces.act U g ∈ Twist.Data.project K L := by
    obtain ⟨y,hy,k,rfl⟩ := (hall U).mp hu
    exact (hall _).mpr ⟨y,hy,k*g,ρ.subspaces.act_mul _ _ _⟩
  refine ⟨(unique_length _ _).trans (by simpa using joined_length ρ hf he (s := s)),
    fun y hy => hn y (unique_mem _ _ y hy),?_,?_,closed⟩
  · rw [output,unique_project hf _ hn]
    exact List.nodup_dedup _
  let U := span K {y | y ∈ L}
  have sub (V : Submodule K M) (hv : V ∈ Twist.Data.project K L) : V ≤ U := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact span_mono (Set.singleton_subset_iff.mpr hy)
  have hx' : K ∙ x ≤ U := sub _ ((hall _).mpr ⟨x,by simp,1,ρ.subspaces.act_one _⟩)
  change U = ⊤
  apply (hi U ?_).resolve_left
  · intro hz
    exact hx (span_singleton_eq_bot.mp (le_bot_iff.mp (hx'.trans hz.le)))
  intro t
  have hv : U.map (ρ.act (j t)).toLinearMap ≤ U := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply span_le.mpr
    intro y hy
    have h := sub _ (closed (K ∙ y) (List.mem_map_of_mem (f := fun z => K ∙ z) hy) (j t))
    exact h (mem_map_of_mem (mem_span_singleton_self y))
  exact fun _ hy => hv (mem_map_of_mem hy)

end GI.LogSquared.Classical.Polar
