module

public import Isomorphism.LogSquared.PerfectRAM.PositionRead

@[expose] public section

/-! # The visible permutation on the ordered marked orbit -/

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

include hn

variable [∀ i, DecidableEq (X i)]
    (test : GI.RAM.First.Affine.Chart.Seed.Matches Γ ρ x f)
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => f i (g i)))

include test hg

theorem table : Scan.Table Γ (fun i => (p i).action.toPerm (g i)) := by
  let m := fun i => (p i).points.length
  apply Scan.table (size p l x hl f data)
  refine position (Γ := Γ.bindFin m) (fun i => p i.1) (fun i => l i.1) (fun i => x i.1)
    (fun i => hl i.1) (fun i => f i.1) (hn.liftFin m) (Word.liftFin data m)
    ?_ (fun i => g i.1) (hg.liftFin m) Sigma.snd (Num.finIndex Γ m)
  intro β Δ e r hr a b ha hb
  exact test Δ (fun i => (e i).1) (fun i => r (some i)) (fun i z => hr (some i) z) a b ha hb

end OrbitRows

open GI.LogSquared.Affine.Marker (localAction)
open GI.LogSquared.Affine (Marker)
open GI.RAM.First.Affine.Chart.Seed (Matches stages)

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
variable (hp : Num Γ (fun i => (Scales.mk (u i).d).P))

variable (hd : Num Γ (fun i => (u i).d))
include h hj hp hd

theorem letters (main : GI.CFSG) :
    Num Γ (fun i => ((u i).marker (j i) main).letters.points.length) :=
  OrbitRows.size (fun i => ((u i).marker (j i) main).letters)
    (fun i => ((u i).marker (j i) main).words)
    (fun i => ((u i).marker (j i) main).element)
    (fun _ => rfl) (fun i => (u i).loop (j i)) (h.traversal j hj hp hd main)

theorem tests (main : GI.CFSG) (g : ∀ i, (u i).fixer (j i))
    (hg : Scan.Table Γ (fun i => (u i).loop (j i) (g i))) :
    Scan.Table Γ (fun i => ((u i).marker (j i) main).tests (g i)) := by
  let _ : ∀ i, DecidableEq ((u i).image (j i)) :=
    fun i => (u i).w.imageEq ((u i).label (j i))
  exact OrbitRows.table (X := fun i => ↥((u i).image (j i)))
    (fun i => ((u i).marker (j i) main).letters)
    (fun i => ((u i).marker (j i) main).words)
    (fun i => ((u i).marker (j i) main).element)
    (fun _ => rfl) (fun i => (u i).loop (j i)) h.seed.degree
    (h.traversal j hj hp hd main) (h.same_mark j hj hp hd main) g hg

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
