module

public import GITheory.LogSquared.Classical.UnionOrbits

@[expose] public section

/-!
# Spanning, invariance and uniqueness of the representative list
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable {J : Type*} [Group J] (Q : ProjectiveRight E J V)

structure FullList (b : ℕ) (xs : List V) : Prop where
  size : xs.length ≤ b
  nonzero : ∀ x ∈ xs, x ≠ 0
  distinct : (project E xs).Nodup
  spans : Spans E xs
  invariant : ∀ L ∈ project E xs, ∀ j : J, Q.subspaces.act L j ∈ project E xs

theorem FullList.weaken {a b : ℕ} {xs : List V} (h : FullList Q a xs) (hab : a ≤ b) :
    FullList Q b xs := ⟨h.size.trans hab,h.nonzero,h.distinct,h.spans,h.invariant⟩

variable [DecidableEq V]

theorem output_spec {forms : List (Dual E V)} (hf : Spans E forms)
    {s : List J} (hs : listGroup s = ⊤) {b : ℕ} {xs : List V} (h : Spans E xs)
    (hx : ∀ x ∈ xs, x ≠ 0 ∧ Covered (Q.subspaces.act (E ∙ x)) b) :
    FullList Q (xs.length * b) (output Q forms s b xs) := by
  classical
  have he := output_iff Q hf hs hx
  have hn := joined_ne Q hx forms s
  refine ⟨(unique_length _ _).trans (joined_length Q hf hx),
    fun x hm => hn x (unique_mem _ _ x hm),?_,?_,?_⟩
  · rw [output,unique_project hf _ hn]
    exact List.nodup_dedup _
  · rw [Spans,eq_top_iff,← h]
    apply span_le.mpr
    intro x hmem
    have hm := (he (E ∙ x)).mpr ⟨x,hmem,1,Q.subspaces.act_one _⟩
    obtain ⟨y,hy,hyx⟩ := List.mem_map.mp hm
    have hle : E ∙ y ≤ span E {z | z ∈ output Q forms s b xs} :=
      span_mono (Set.singleton_subset_iff.mpr hy)
    change E ∙ y = E ∙ x at hyx
    rw [hyx] at hle
    exact hle (mem_span_singleton_self x)
  intro L hl j
  obtain ⟨x,hm,k,rfl⟩ := (he L).mp hl
  exact (he _).mpr ⟨x,hm,k*j,Q.subspaces.act_mul _ _ _⟩

end GI.LogSquared.Classical.Twist.Data
