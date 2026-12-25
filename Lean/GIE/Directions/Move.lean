module

public import GIE.Directions.Read
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.Quartic.Affine.Change.Action

@[expose] public section

/-! # Moving the selected form and evaluating its orbit on a spanning list -/

noncomputable section
namespace GIE.Directions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical

open scoped Root
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Labels
open GI.LogSquared GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Coordinates.Native
open GIE.Positions
variable {α : Type} {Γ : Context α} {x : α → Root}

open GIE.Arrays
open GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Affine.Chart

def dual (z : Root) : RightAction z.N.G (Dual (ZMod z.p) z.N.V) where
  act f g := f.comp (z.N.action.act g⁻¹)
  act_one f := by ext v; simp only [inv_one,LinearMap.comp_apply,LinearRight.act_one]
  act_mul f g t := by ext v; simp only [mul_inv_rev,LinearMap.comp_apply,LinearRight.act_mul]

abbrev atPoint (z : Root) := (dual z).act (seed z)

theorem equality (z : Root) (g t : z.N.G) :
    (∀ j : Fin z.N.coords.gens.length, atPoint z g (z.N.coords.gens.get j) =
        atPoint z t (z.N.coords.gens.get j)) ↔ atPoint z g = atPoint z t := by
  refine ⟨fun h => sub_eq_zero.mp (LinearMap.ext (z.N.coords.zero_of_gens _ ?_)),
    fun h _ => by rw [h]⟩
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
  exact sub_eq_zero.mpr (h i)

variable (w : Word Γ (fun i => (x i).packet))
include w

theorem moved (g : ∀ i, (x i).N.G) (hg : Scan.Table Γ (fun i => (x i).act (g i)))
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => Elimination.row (x i).N.coords.tests (v i))) :
    Coeff Γ (fun i => atPoint (x i) (g i) (v i)) := by
  have d := source (x := x) w
  have a : Scan.Table Γ (fun i => (x i).act (g i)⁻¹) :=
    Word.congr (hg.inv d.degree) fun i => by dsimp only; rw [map_inv]
  have e := (d.evaluate (fun i => (x i).view.faithful) _ a).1
  exact seed_eval (x := x) w _ (Change.on_vector d (fun i => (g i)⁻¹) v e hv)

theorem equal (g t : ∀ i, (x i).N.G) (hg : Scan.Table Γ (fun i => (x i).act (g i)))
    (ht : Scan.Table Γ (fun i => (x i).act (t i))) :
    Truth Γ (fun i => atPoint (x i) (g i) = atPoint (x i) (t i)) := by
  let d := source (x := x) w
  let n := fun i => (x i).N.coords.gens.length
  have a := Elimination.all_rows (cs := fun i => (x i).N.coords.tests)
    (xs := fun i => (x i).N.coords.gens) d.width d.basis
  let z := fun y : Σ i, Fin (n i) => x y.1
  let v := fun y : Σ i, Fin (n i) => (x y.1).N.coords.gens.get y.2
  have b := moved (x := z) (w.liftFin n) (fun y => g y.1) (hg.liftFin n) v a
  have c := moved (x := z) (w.liftFin n) (fun y => t y.1) (ht.liftFin n) v a
  have u := Truth.num b.num c.num
  apply Truth.iff (Truth.all (F := fun i j =>
    atPoint (x i) (g i) ((x i).N.coords.gens.get j) =
      atPoint (x i) (t i) ((x i).N.coords.gens.get j)) d.height ?_) (fun i => equality _ _ _)
  exact u.iff fun y => (ZMod.val_injective _).eq_iff

end GIE.Directions
