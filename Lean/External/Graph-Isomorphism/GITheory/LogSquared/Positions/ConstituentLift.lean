module

public import GITheory.LogSquared.Positions.ConstituentKernel

@[expose] public section

/-!
# Restriction to a simple constituent with no increase in the tuple bound
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}
variable {N : Subgroup J} {U : Submodule E V} (h : Constituent N U)
include h

variable [N.Normal] (p : J →* T)

theorem Constituent.lift (q : (onSpace (J := J) U).range →* T) (hq : Function.Surjective q)
    (he : ∀ a : preserver U, q ((onSpace U).rangeRestrict a) = p a.val)
    (hs : Sees q n) : Sees p n := by
  obtain ⟨l,hl,t,ht⟩ := hs
  have hne : ∃ v ∈ l, v ≠ 0 := by
    by_contra! hz
    obtain ⟨g,hg⟩ := hq t
    exact ht g (fun v hv => by rw [hz v hv,map_zero]) hg
  obtain ⟨v,hv,hv'⟩ := hne
  refine ⟨l.map Subtype.val,by simpa using hl,t,?_⟩
  intro g hg
  have hfix (w) (hw : w ∈ l) : g.val w.val = w.val :=
    hg _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
  let a : preserver U :=
    ⟨g,h.fixes v.property (fun e => hv' (Subtype.ext e)) g (hfix v hv)⟩
  exact fun e => ht _ (fun w hw => Subtype.ext (hfix w hw)) ((he a).trans e)

theorem Constituent.restrict [Finite V] (hj : Linear.Primitive J)
    (hc : Subgroup.centralizer (N : Set J) ≤ p.ker) (hn : 1 ≤ n)
    (hs : ∀ q : (onSpace (J := J) U).range →* T, Function.Surjective q → Sees q n) :
    Sees p n := by
  by_cases ho : Function.Surjective (p.comp (preserver U).subtype)
  · obtain ⟨q,hq,he⟩ := Simple.descend_range (onSpace U) _ ho (h.descends hj p hc)
    exact h.lift p q hq he (hs q hq)
  unfold Function.Surjective at ho
  push Not at ho
  obtain ⟨t,ht⟩ := ho
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.nonzero
  exact ⟨[v],hn,t,fun g hg => ht ⟨g,h.fixes hv hv' g (hg _ (by simp))⟩⟩

end Test

end GI.LogSquared.Positions
end

