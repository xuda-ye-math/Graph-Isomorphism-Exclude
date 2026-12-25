module

public import GIE.Affine.Translation
public import GIE.Directions.Write
public import GIE.Layers.Write
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Selection

@[expose] public section

/-! # From the chosen endpoints to the numbered hyperplanes -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}
open GI.Vector.Affine.Frame.Chief GIE.Directions
open scoped Classical Elementary IsMulCommutative
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
variable (h : ∀ i, (e i).comm) (w : Ready Γ e) (main : GI.CFSG)

def imagePerm (q : Gap) (h : q.comm) (main : GI.CFSG) :
    q.R →* Perm (Fin (q.board h main).size) :=
  (q.board h main).perm (q.motion h)

include w

theorem elementary_data :
    Abelian.Visible (z := fun i => (e i).low) (fun i => (e i).abelian (h i)) Γ :=
  Abelian.exposed (z := fun i => (e i).low) (fun i => (e i).abelian (h i)) w.toGiven.packet

theorem board_data : Known Γ (fun i => (e i).board (h i) main) :=
  ⟨(elementary_data h w).packet.write,Cap.fixed_power w.budget Positions.radius⟩

theorem translate_table (g : ∀ i, (e i).R) (s : Scan.Table Γ (fun i => (g i).val))
    (y : ∀ i, (e i).R) (hy : Scan.Table Γ (fun i => (y i).val))
    (l : ∀ i, (e i).proj (y i) = ((e i).shift (h i) (g i)).toMul.val) :
    Scan.Table Γ (fun i => (e i).imagePerm (h i) main (g i)) := by
  have t := (elementary_data h w).row y hy (fun i => (e i).shift (h i) (g i)) l
  exact (board_data h w main).table (fun i => (e i).motion (h i)) g s t

end GIE.Descent.Gap
