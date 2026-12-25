module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Comparison
public import GIReduce.Abelian.Preliminary.Cover.Detect

@[expose] public section

/-!
# Numbering both projections without a bound on the chart group

The class bound is inherited from the denoted group. The possibly
larger chart is used only for the original lists. Agreement of the
top subgroups is tested by mutual inclusion with two sifts.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match

open Subgroup Function GI.Faithful GI.Faithful.Linked GI.Service

variable {G Q H I : Type} [Group G] [Group Q] [Group H] {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    {k w d s : ℕ} {u : I ≃ Fin k} (U : Numbered d s Q)

def board (t : ℕ) : Q × Perm t →* Perm (s+t) :=
  Presented.Side.productAction U.action (MonoidHom.id _)

theorem board_faithful (t : ℕ) : Injective (board U t) :=
  Presented.Side.productAction_injective _ _ U.injective (fun _ _ h => h)

variable (q : H →* G) (S T : GeneratorCoset H)

abbrev side := (listGroup S.generators).map q

def topList (π : G →* Q) := S.generators.map (π.comp q)

theorem topList_eq (π : G →* Q) : listGroup (topList q S π) = (side q S).map π := by
  rw [topList,listGroup_map,side,map_map]

def common (π : G →* Q) : Bool :=
  letI := U.injective.decidableEq
  Cover.same U.domain (topList q T π) (topList q S π)

theorem common_iff (π : G →* Q) :
    common U q S T π = true ↔ (side q S).map π = (side q T).map π := by
  let := U.injective.decidableEq
  rw [common,Cover.same_iff,topList_eq,topList_eq]

def numberedTop (π : G →* Q) : Numbered d s ((side q S).map π) :=
  U.subgroup _ _ (topList_eq q S π)

namespace Motion

variable (D : Motion π e E u w)

def imageList := S.generators.map (D.image.comp q)

theorem imageList_eq : listGroup (D.imageList q S) = (side q S).map D.image := by
  rw [imageList,listGroup_map,side,map_map]

def numbered (hg : GammaHat d G) : Numbered d (s+k*w) ((side q S).map D.image) where
  action := (board U _).comp ((side q S).map D.image).subtype
  injective := (board_faithful U _).comp (subtype_injective _)
  gens := fullList _ _ (D.imageList_eq q S)
  generated := fullList_eq _ _ (D.imageList_eq q S)
  classBound := GammaHat.of_surjective _ (D.image.subgroupMap_surjective _)
    (hg.subgroup (side q S))

end Motion
end GI.Abelian.Preliminary.Match
