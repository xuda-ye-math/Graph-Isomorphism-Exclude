module

public import GIReduce.Vector.Selection.Cut
public import GIReduce.Vector.Selection.Forest
public import GIReduce.Position.Batches.Mixed.Covers

@[expose] public section

/-!
# Build the original hierarchy once and follow it down the recursion

The initial group is just the image on positions. There is no
hypothesis on the simple factors of the kernel of this action.
All possible vector children at a fixed row have the same lifting data.
-/

namespace GI.Position.Batches.Mixed.Node

open GI.Tables GI.Selection

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F] (N : Node.{u} G ι P F t)

abbrev positions := N.A.onPositions N.η
abbrev initialGroup := (N.A.outer N.η).range
abbrev initialAction := RightAction.ofPerm N.initialGroup.subtype

def start : Track N.initialAction N.positions := Track.fromImage (N.A.outer N.η)

def imageGens := N.R.actual.map (N.A.outer N.η).rangeRestrict

theorem imageGens_top : listGroup N.imageGens = ⊤ := by
  rw [imageGens,listGroup_map,N.R.actual_top,
    Subgroup.map_top_of_surjective _ (MonoidHom.rangeRestrict_surjective _)]

def hierarchy {d : ℕ} (hd : 5 ≤ d) (hs : Sizes d N.initialGroup) :
    Selection.Family N.initialAction d N.degree :=
  Selection.build N.initialAction N.imageGens N.imageGens_top N.R.positionsDomain hd hs

variable {H Z : Type} [Group H] {ρ : RightAction H Z} (T : Track ρ N.positions)
variable (p : N.Rows) (i : p.Index)

abbrev rowGroup := (N.A.intoParent N.η p i).range

def nextTrack : Track ρ ((N.A.shrink (p.atRow i)).onPositions (N.A.childMap N.η p i)) :=
  T.project (N.A.embedKept (p.atRow i)) (N.A.intoParent N.η p i)
    (N.A.ontoChild N.η p i) (MonoidHom.rangeRestrict_surjective _)
    (N.A.kept_agrees N.η p i)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

noncomputable abbrev below (q : N.Vector p i) (h : N.Valid p i q) (a : N.Coefficients p i q) :
    Track ρ (N.child p i q h a).positions := N.nextTrack T p i

theorem below_group (q : N.Vector p i) (h : N.Valid p i q) (a : N.Coefficients p i q) :
    (N.below T p i q h a).group = T.lift (N.rowGroup p i) := rfl

end GI.Position.Batches.Mixed.Node
