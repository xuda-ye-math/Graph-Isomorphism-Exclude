module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreByTails
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreShift

@[expose] public section

/-! # Return the correction from its numbered action and two vectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


open GI.LogSquared.Models GI.LogSquared.Positions.Mixed
variable {F V : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (F i) (V i)] [∀ i, Fact (x i).p.Prime]
    [∀ i, Finite (F i)] [∀ i, DecidableEq (F i)] [∀ i, Algebra (ZMod (x i).p) (F i)]
    {e n : α → ℕ} (M : ∀ i, LineModel (x i).A (F i) (V i))
    (b : ∀ i, Basis (Fin (n i)) (F i) (V i)) (v w : ∀ i, V i) (t : ∀ i, (x i).upper)
    (c : ∀ _ : α, CoverFacts) (f : ∀ _ : α, PolarFacts)
    (field : ∀ i, Basis (Fin (e i)) (ZMod (x i).p) (F i))

open GI.RAM.Quartic

def Moved (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {a : β → α}, Inclusion Γ Δ a →
    ∀ g : ∀ i, branch (z (a i)), Scan.Table Δ (fun i => perm z (a i) (g i)) →
      ValueAccess (fun i => field (a i)) (fun i => b (a i)) Δ
        (fun i => destination (x (a i)) (z (a i)) (M (a i)) (w (a i)) (t (a i)) (g i))

theorem orderedAnswers (hc : Nonunit.Visible Γ field) (hn : Num Γ n)
    (hm : Num Γ (fun i => (x i).points.length))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    (hl : Lists h main z Γ)
    (hs : PermList Γ (fun i => (selected (x i) (h i) (main i) (z i)).generators.map (perm z i)))
    (a : BothActions M b field Γ)
    (hv : ValueAccess field b Γ v)
    (hw : Moved z M b w t field Γ) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction
      (((x i).installedPlan (M i) (h i) (main i) (b i) (v i) (w i) (c i) (f i) (field i)).correction
        (t i) (z i))) := by
  have one : Word Γ (fun i => Solvable.reply (x i).stabilizerAction
      (output h main z (answersAt h main z M b v w t field) i)) := by
    refine byTails h main z hm hz hl (answersAt h main z M b v w t field) ?_
    intro β Δ j inc g hg
    exact readTail (fun i => h (j i)) (fun i => main (j i)) (fun i => z (j i))
      (fun i => M (j i)) (fun i => b (j i)) (fun i => v (j i)) (fun i => w (j i))
      (fun i => t (j i)) (fun i => field (j i)) g (hc.weaken inc) (hn.weaken inc)
      (hm.weaken inc) (hs.weaken inc) (BothActions.pull M b field a inc)
      (pullValue b v field hv inc) (hw inc g hg)
  apply one.congr
  intro i
  exact congrArg (Solvable.reply (x i).stabilizerAction)
    (installed (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (c i) (f i) (field i)).symm

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
