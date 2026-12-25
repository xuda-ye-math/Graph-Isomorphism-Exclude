module

public import Isomorphism.LogSquared.PerfectRAM.PositionTest

@[expose] public section

/-! # Reading a roster action from the visible representatives -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


namespace OrbitRows

variable {G X : α → Type} [∀ i, Group (G i)] {ρ : ∀ i, RightAction (G i) (X i)}
    (p : ∀ i, GI.Tables.Roster (ρ i)) (l : ∀ i, List (G i)) (x : ∀ i, X i)
    (hl : ∀ i, (p i).points = (l i).map ((ρ i).act (x i)))
    {n : α → ℕ} (f : ∀ i, G i →* Perm (n i))
    (hn : Num Γ n) (data : PermList Γ (fun i => (l i).map (f i)))

include hl data

theorem size : Num Γ (fun i => (p i).points.length) :=
  (Atom.Probe.count (l := l) (f := fun i => f i) data).congr fun i =>
    (length (p i) (l i) (x i) (hl i)).symm

include hn

theorem word (a : ∀ i, (p i).Index) (ha : Num Γ (fun i => (a i).val)) :
    Scan.Table Γ (fun i => f i (rep (p i) (l i) (x i) (hl i) (a i))) :=
  Atom.Probe.get (l := l) (f := fun i => f i) data hn
    (i := fun i => (a i).cast (length (p i) (l i) (x i) (hl i))) ha

variable [∀ i, DecidableEq (X i)]
    (test : GI.RAM.First.Affine.Chart.Seed.Matches Γ ρ x f)
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => f i (g i)))

include test hg

theorem position (a : ∀ i, (p i).Index) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((p i).action.toPerm (g i) (a i)).val) := by
  let m := fun i => (p i).points.length
  let r := fun i => rep (p i) (l i) (x i) (hl i)
  have w := word p l x hl f hn data a ha
  have moved : Scan.Table Γ (fun i => f i (r i (a i) * (g i)⁻¹)) := by
    apply Word.congr (w.mul (hg.inv hn) hn)
    intro i
    simp only [r,map_mul,map_inv]
  have b := word (Γ := Γ.bindFin m) (fun i => p i.1) (fun i => l i.1)
    (fun i => x i.1) (fun i => hl i.1) (fun i => f i.1) (hn.liftFin m)
    (Word.liftFin data m) Sigma.snd (Num.finIndex Γ m)
  apply Rows.RowMarks.locate (size p l x hl f data)
  apply (test (Γ.bindFin m) Sigma.fst some (fun _ _ => rfl)
    (fun i => r i.1 i.2) (fun i => r i.1 (a i.1) * (g i.1)⁻¹) b (moved.liftFin m)).congr
  intro i
  exact congrArg bit (propext (hits (p i.1) _ _ (hl i.1) _ _ _))

end OrbitRows

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
