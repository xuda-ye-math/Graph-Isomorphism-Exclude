module

public import GITheory.LogSquared.Positions.RankMerge
public import GITheory.LogSquared.Positions.ConstituentKernel

@[expose] public section

/-!
# Faithful restriction of a normal subgroup to any simple constituent
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

open Module
open scoped GI.Linear
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {c w : ℕ}

namespace Test.Constituent
variable {N : Subgroup J} {U : Submodule E V} (h : Constituent N U)

def action : N →* (U ≃ₗ[E] U) :=
  (onSpace U).comp (Subgroup.inclusion (stable_le N U h.stable))

include h

theorem faithful [Finite V] [N.Normal] (hj : Linear.Primitive J) :
    Injective h.action := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  exact Subtype.ext (h.detect hj a.val a.property fun x hx =>
    congrArg Subtype.val (DFunLike.congr_fun ha (⟨x,hx⟩ : U)))

theorem simple_action : Linear.Irreducible h.action := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr h.nonzero,?_⟩
  intro W hw
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  let D := W.map U.subtype
  have hd : D ≠ ⊥ := by
    intro he
    apply hb
    apply W.eq_bot_iff.mpr
    intro x hx
    exact Subtype.ext (show x.val ∈ (⊥ : Submodule E V) from
      he.le (show x.val ∈ D from ⟨x,hx,rfl⟩))
  have hs : StableFor N D := by
    rintro a ha _ ⟨x,hx,rfl⟩
    exact ⟨_,hw ⟨a,ha⟩ x hx,rfl⟩
  have hle : D ≤ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨y,hy,e⟩ := h.minimal D hle hd hs x.property
  exact U.subtype_injective (show U.subtype y = U.subtype x from e) ▸ hy

end Test.Constituent

namespace ProfileBound

theorem pull {G H : Type} [Group G] [Group H] {d : ℕ} (f : G →* H) (hf : Injective f)
    (h : ProfileBound f.range d c w) : ProfileBound G d c w := by
  intro I _ T _ _ _ _ p hp
  obtain ⟨q,hq,_⟩ := Simple.descend_range f p hp ((f.ker_eq_bot hf).le.trans bot_le)
  exact h q hq

end ProfileBound

end GI.LogSquared.Positions
end

