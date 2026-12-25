module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameScan
public import Isomorphism.LogSquared.CoordinateRAM.PointAccess

@[expose] public section

/-! # Use the retained slot weight and discard both kinds of light position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

open GI.RAM.Quartic

def selectedWeight {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) [Nontrivial N.V] [DecidableEq P]
    (j : C.activeSlots) :=
  match outcome C j with
  | none => 1
  | some a => a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a)

theorem weight_original (v : Branch) (i : v.z.C.activeSlots) :
    weightAt v.z.C i v.z.O = selectedWeight v.z.C (v.z.O.embed (v.z.O.kind i)) := by
  unfold weightAt selectedWeight
  cases outcome v.z.C (v.z.O.embed (v.z.O.kind i)) <;> rfl

theorem weight_rep (v : Branch) (i : v.z.C.activeSlots) :
    localWeight v.z.C v.z.O (v.z.O.kind i) = weightAt v.z.C i v.z.O := by
  unfold localWeight
  rw [weight_original v,weight_original v,v.z.O.kind_embed]

def markedHeavy (v : Branch) (r : v.z.Row) : Prop :=
  v.z.tag r = 0 ∧ ¬compress v.z.C (v.z.origin r) ∧
    Cutoff.threshold v.z.N.action.weight ≤ weightAt v.z.C (v.z.origin r) v.z.O

theorem heavy_row (v : Branch) (r : v.z.Row) :
    Cutoff.threshold v.z.N.action.weight ≤
      v.z.R.weight v.z.c v.z.main v.z.O (v.z.R.rowEquiv v.z.c v.z.main v.z.O r) ↔
        v.markedHeavy r := by
  cases r with
  | inr a => exact iff_of_false (Row.one_light _).not_ge (fun h => Nat.succ_ne_zero _ h.1)
  | inl b =>
    cases b with
    | inl x => exact iff_of_false (v.z.R.light x).not_ge (fun h => h.2.1 x.property)
    | inr x =>
      constructor
      · intro he
        refine ⟨rfl,x.property.1,?_⟩
        change _ ≤ localWeight v.z.C v.z.O (v.z.O.kind x.val) at he
        rw [weight_rep v] at he
        exact he
      · intro h
        change _ ≤ localWeight v.z.C v.z.O (v.z.O.kind x.val)
        rw [weight_rep v]
        exact h.2.2

theorem heavy_site (v : Branch) (s : v.board.Site) :
    v.board.isHeavy s ↔ v.markedHeavy (v.position s) := by
  have e := v.z.R.identical v.z.c v.z.main v.z.O v.D (v.position s)
  dsimp only [PointBoard.isHeavy,board,PointBoard.positions,atlas]
  have he := (iff_of_eq (congrArg (fun t => Cutoff.threshold v.z.N.action.weight ≤ t) e)).trans
    (v.heavy_row (v.position s))
  unfold Cutoff.threshold at he
  with_reducible_and_instances exact he

theorem slots (v : Branch) : Fintype.card v.board.X ≤ v.board.u :=
  (v.z.R.linear v.z.c v.z.main v.z.O v.D).slots

theorem mass (v : Branch) : v.board.costNames =
    2 ^ (∑ x, v.z.R.weight v.z.c v.z.main v.z.O x) :=
  by
    dsimp only [PointBoard.costNames,board,atlas]
    have e := v.z.R.mass_eq v.z.c v.z.main v.z.O v.D
    with_reducible_and_instances exact congrArg (fun t : ℕ => (2 : ℕ) ^ t) e

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
