module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightLinear
public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRowLists

@[expose] public section

/-! # Use one marked stabilizer scan for the actual row generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
open PrefixRead PointBoard.BranchPlan.Reached

variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

variable {l : ∀ i, Reached (d i)} (v : ∀ i, (l i).Hit (u i))
    (m : ∀ i, (decks v i).A.Frame) (j : ∀ i, Option (decks v i).I)

theorem generatorList (h : LightBoard Γ x) (a : Aligned v Γ)
    (cap : Num Γ (fun i => rowCap (x i).u (r i))) (f : FixedLetters Γ x) (z : Sizes Γ x)
    (wm : FrameWord Γ (decks v) m) (hm : Fit (decks v) m) (hj : EligibleMark Γ (decks v) j) :
    PermList Γ (fun i => ((decks v i).D.gens (m i) (j i)).map ((l i).allowedAction (u i))) := by
  have p := (rowLists v h.tests.toLengths a cap m hm j (checkedRows v f h.names z m wm j hj)).2
  apply Word.congr p
  intro i
  exact congrArg (Codec.permutation _).list.put
    (List.map_congr_left (fun g _ => (v i).left_action g))

theorem representative (g : ∀ i, (decks v i).G) (w : MoveWord Γ (decks v) g) :
    Scan.Table Γ (fun i => (x i).fullAction (g i).val) :=
  Word.congr w fun i => congrArg (Codec.permutation _).put ((v i).left_action (g i))

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
