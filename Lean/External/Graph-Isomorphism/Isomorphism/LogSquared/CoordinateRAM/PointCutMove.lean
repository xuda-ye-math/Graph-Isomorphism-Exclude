module

public import Isomorphism.LogSquared.CoordinateRAM.PointBranchWeighted

@[expose] public section

/-! # Move short masks by the inverse light action in the same numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

variable (a : PointBoard)

abbrev ShortRow (r : ℕ) := Short a.A a.w a.u r
abbrev rowAction (r : ℕ) := permute a.D (namedMap a.D a.upper.subtype) r

theorem row_mem {r : ℕ} (k : a.ShortRow r) (g : a.fixedGroup) (j : Fin a.lightDeck.n) :
    j ∈ a.lightDeck.image (a.rowAction r |>.act k g).val ↔
      a.lightAt (a.lightAction.act (a.lightDeck.slot j) g⁻¹) ∈ a.lightDeck.image k.val := by
  erw [Cover.Board.member,Cover.Board.member]
  change _ ↔ a.lightDeck.rank.symm (a.lightDeck.rank _) ∈ k.val
  erw [Equiv.symm_apply_apply]
  refine (subsets_mem (light a.D (namedMap a.D a.upper.subtype)) k.val g _).trans ?_
  change _ ↔ (light a.D (namedMap a.D a.upper.subtype) g⁻¹).outer⁻¹ _ ∈ k.val
  rw [map_inv]
  simp

variable {r : α → ℕ} (h : Names Γ x) (k : ∀ i, (x i).ShortRow (r i))
    (hk : LightMask Γ x (fun i => (k i).val))

include h hk

theorem Names.moveRow (g : ∀ i, (x i).fixedGroup)
    (hg : Scan.Table Γ (fun i => (x i).stabilizerAction (g i))) :
    LightMask Γ x (fun i => (((x i).rowAction (r i)).act (k i) (g i)).val) := by
  let n := fun i => (x i).lightDeck.n
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have gi : Scan.Table Γ (fun i => (x i).stabilizerAction (g i)⁻¹) :=
    Word.congr (hg.inv h.total) fun _ => by dsimp only; rw [map_inv]
  have m := (h.pull inc).moveLight (fun z => (x z.1).lightDeck.slot z.2)
    ((Num.finIndex Γ n).congr fun z => congrArg Fin.val
      ((x z.1).lightDeck.rank.apply_symm_apply z.2).symm)
    (fun z => (g z.1)⁻¹) (gi.liftFin n)
  apply Listed.Spread.encode h.lightCount
  apply SetWord.make h.lightCount
  exact (((Cover.Shown.slots hk).liftFin n).mem _ m).congr fun z =>
    congrArg bit (propext ((x z.1).row_mem (k z.1) (g z.1) z.2).symm)

theorem Names.matchRows :
    Seed.Matches Γ (fun i => (x i).rowAction (r i)) k (fun i => (x i).stabilizerAction) := by
  intro β Δ e v he g z hg hz
  have inc : Inclusion Γ Δ e := ⟨v,he⟩
  have m := (h.pull inc).moveRow (r := r ∘ e) (fun i => k (e i)) (hk.pull e v he)
  exact (Cover.Shown.equal (m g hg) (m z hz)).congr fun _ =>
    congrArg bit (propext Subtype.ext_iff.symm)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
