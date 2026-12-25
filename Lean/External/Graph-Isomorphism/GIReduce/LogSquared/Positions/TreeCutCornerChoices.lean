module

public import GIReduce.LogSquared.Positions.TreeCutCornerBridge
public import GITheory.Group.Simple.Points

@[expose] public section

/-!
# Existence of auxiliary data for the dimension bound, without any bit cost claim
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.LogSquared.Classical.Natural

def shortSeeds (H : Type) [Group H] [Finite H] : Passive.Seeds H :=
  let he := GI.RightAction.exists_short_generators H
  ⟨he.choose,he.choose_spec.1,he.choose_spec.2⟩

def finiteSupply (F K : Type) [Field F] [Group K] : Supply F K := by
  intro H W _ _ _ _ _ _ _
  exact ⟨shortSeeds H,finrank F W,Module.finBasis F W⟩

theorem proper_if_reducible {F H W : Type} [Field F] [Group H] [AddCommGroup W]
    [Module F W] (T : Blocks.Sections.Cover F F H W)
    (h : ¬ InnerIrreducible (projective T) (MonoidHom.id H)) : Nonempty (Proper T) := by
  unfold InnerIrreducible at h
  push Not at h
  obtain ⟨U,hu,hn,hp⟩ := h
  refine ⟨⟨U,T.stable_of_le ?_,hn,hp⟩⟩
  rintro g _ ⟨x,hx,rfl⟩
  exact hu g x hx

def finiteSplit (F : Type) [Field F] : Splitter F := by
  classical
  intro H W _ _ _ _ _ T
  by_cases h : InnerIrreducible (projective T) (MonoidHom.id H)
  · exact .inl ⟨h⟩
  exact .inr (Classical.choice (proper_if_reducible T h))

def finiteTools {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (x : Component p G)
    (K : Type) [Group K] : Tools x K :=
  ⟨finiteSupply x.F K,finiteSplit x.F⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

