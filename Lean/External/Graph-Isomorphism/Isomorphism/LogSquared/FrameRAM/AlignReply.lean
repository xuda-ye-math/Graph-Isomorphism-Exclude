module

public import Isomorphism.LogSquared.FrameRAM.AlignTails
public import Isomorphism.LogSquared.FrameRAM.AlignProgram

@[expose] public section

/-! # Return the alignment stabilizer generators as well as a successful representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead Support
open scoped _root_.Classical
variable (v : Node) (l : List v.v.P.I) (k : ℕ) (j : Fin (words l.length k).length)
local notation "K" => (v.cutGroup (v.batch l k j))

attribute [local instance] eqH coeffAlg coeffTower oppTower

abbrev matching := v.matchRows (v.cutList l k j) (v.cutTails l k j)

theorem cutList_eq :
    listGroup (v.cutList l k j) = K := by
  have _ := Finite.of_injective _ v.faithful
  rw [cutList,SmallMeet.correct _ _ _ (v.cutIndex l k j),v.seed_top,
    inf_eq_left.mpr le_top]

def alignmentReply :
    Stack.Reply (v.alignSet K) := by
  let _ := Finite.of_injective _ v.faithful
  let D := v.v.domain
  have he := v.match_exact (v.cutList l k j) (v.cutTails l k j) K
    (v.cutList_eq l k j) (v.cutCover l k j)
  refine ⟨retain D.ρ D.points (v.matching l k j),
    (retain_correct _ _ D.faithful D.covers _).trans he,?_⟩
  intro c hc
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hc
  exact (compressWith_order (Sift.fastMember_correct D.ρ D.faithful D.points D.covers)
    g.generators).trans (Subgroup.card_le_card_group _)

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {k : α → ℕ} (span : SpanRead Γ a l k) (j : ∀ i, Fin (words (l i).length (k i)).length)

include span in
theorem Entry.alignWord (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (large : ∀ i, (a i).z.M < (a i).v.active) (hj : Num Γ (fun i => (j i).val))
    (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis)) :
    Word Γ (fun i => (a i).output ((a i).alignmentReply (l i) (k i) (j i)).answer) := by
  have w := h.toData.matchWord (fun i => (a i).cutList (l i) (k i) (j i))
    (fun i => (a i).cutTails (l i) (k i) (j i)) (h.cutRows span j p large hj).1
    (h.tailRows span j p large hj) c
  let D := fun i => (a i).v.domain
  exact GI.RAM.QuarticProjection.Cyclic.shorten
    (fun i => (a i).act) (fun i => (a i).faithful)
    (fun i => Sift.fastMember (D i).ρ (D i).points)
    (fun i => Sift.fastMember_correct _ (D i).faithful _ (D i).covers)
    (fun i => (a i).matching (l i) (k i) (j i)) h.degree w

end Node

end GI.LogSquared.FrameRAM
end
