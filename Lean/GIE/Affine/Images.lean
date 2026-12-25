module

public import GIE.Affine.Input

@[expose] public section

/-! # Construct the generator images on the two known sides of the supplement -/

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

include w

theorem complement_images :
    PermList Γ (fun i => (e i).target.map ((e i).imagePerm (h i) main)) := by
  let n i := (e i).target.length
  have p : PermList Γ (fun i => (e i).target.map (e i).R.subtype) :=
    Word.congr w.theta fun i => by simp only [target_val]
  have t := mapped_entry (fun i => (e i).target) (fun i => (e i).R.subtype) p w.degree
  have count : Num Γ n := p.count.congr fun _ => List.length_map _
  apply Atom.Probe.mapTables (l := fun i => (e i).target)
    (fun i => (e i).imagePerm (h i) main) count
  refine translate_table (e := fun z : Pos n => e z.1) (fun z => h z.1) (w.lift n) main
    (fun z => (e z.1).target.get z.2) t (fun _ => 1) (Scan.Table.identity (w.degree.liftFin n)) ?_
  intro z
  have u : (e z.1).target.get z.2 ∈ (e z.1).P := Subgroup.subset_closure (List.get_mem _ _)
  rw [map_one,(e z.1).shift_trivial _ _ u]
  rfl

theorem translation_images :
    PermList Γ (fun i => (e i).topList.map ((e i).imagePerm (h i) main)) := by
  let n i := (e i).topList.length
  have p := w.toGiven.upper
  have t := mapped_entry (fun i => (e i).topList) (fun i => (e i).R.subtype) p w.degree
  have count : Num Γ n := p.count.congr fun _ => List.length_map _
  apply Atom.Probe.mapTables (l := fun i => (e i).topList)
    (fun i => (e i).imagePerm (h i) main) count
  refine translate_table (e := fun z : Pos n => e z.1) (fun z => h z.1) (w.lift n) main
    (fun z => (e z.1).topList.get z.2) t (fun z => ((e z.1).topList.get z.2)⁻¹)
    (t.inv (w.degree.liftFin n)) ?_
  intro z
  apply shift_upper
  rw [U,← family_exact]
  exact Subgroup.subset_closure (List.get_mem _ _)

theorem affine_images : Images (e := e) Γ (fun i => (e i).imagePerm (h i) main) :=
  w.toGiven.change (board_data h w main).size (complement_images h w main)
    (translation_images h w main)

end GIE.Descent.Gap
