module

public import GITheory.Vector.Selection.Track

@[expose] public section

/-!
# Subsets in the original and current actions

Transporting by the retained embedding preserves the complete orbit,
including its cardinality. The lifted subgroup stabilizes the image
of every batch stabilized before projecting to the complement.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X L Y N Z : Type} [Group G] [Group L] [Group N] {ρ : RightAction G X}
    {σ : RightAction L Y} {τ : RightAction N Z}

theorem Agrees.on_set {e : Y ↪ X} {g : G} {l : L} (h : Agrees ρ σ e g l)
    (F : Finset Y) :
    (action ρ).act (F.map e) g = ((action σ).act F l).map e := by
  change (F.map e).map (ρ.actEquiv g).toEmbedding = (F.map (σ.actEquiv l).toEmbedding).map e
  rw [Finset.map_map,Finset.map_map]
  exact congrArg F.map (Function.Embedding.ext h)

namespace Track

variable (T : Track ρ σ) (F : Finset Y)

theorem stable (h : Stable σ ⊤ F) : Stable ρ T.group (F.map T.keep) := by
  intro g hg
  obtain ⟨l,he⟩ := T.forward g hg
  rw [he.on_set,h _ (Subgroup.mem_top _)]

theorem lift_stable (U : Subgroup L) (h : Stable σ U F) :
    Stable ρ (T.lift U) (F.map T.keep) := by
  rintro _ ⟨_,l,hl,he⟩
  rw [he.on_set,h _ hl]

theorem tracked {H : Finset Y} (hh : H ∈ images (action σ) ⊤ F) :
    H.map T.keep ∈ images (action ρ) T.group (F.map T.keep) := by
  obtain ⟨l,_,rfl⟩ := (mem_images _ _ _ _).mp hh
  obtain ⟨g,hg,he⟩ := T.back l
  exact (mem_images _ _ _ _).mpr ⟨g,hg,he.on_set _⟩

def inject (u : images (action σ) ⊤ F) : images (action ρ) T.group (F.map T.keep) :=
  ⟨u.val.map T.keep,T.tracked F u.property⟩

theorem inject_bijective : Function.Bijective (T.inject F) := by
  constructor
  · intro u v h
    exact Subtype.ext (Finset.map_injective T.keep (congrArg Subtype.val h))
  · rintro ⟨_,g,rfl⟩
    obtain ⟨l,he⟩ := T.forward g.val g.property
    exact ⟨⟨_,(mem_images _ _ _ _).mpr ⟨l,Subgroup.mem_top _,rfl⟩⟩,Subtype.ext (he.on_set _).symm⟩

theorem size :
    volume (action ρ) T.group (F.map T.keep) = volume (action σ) ⊤ F :=
  (Nat.card_congr (Equiv.ofBijective _ (T.inject_bijective F))).symm

end Track
end GI.Selection
