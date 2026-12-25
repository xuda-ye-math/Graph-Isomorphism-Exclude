module

public import GIE.Directions.Product
public import GIE.Arrays.Predicates

@[expose] public section

/-! # Charge the search for the first nonzero prime-field test -/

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

open GIE.Machine GIE.Arrays
open GI.RAM.First.Quartic.Inflation
variable (w : Word Γ (fun i => (x i).packet))
include w

theorem source : Data Γ (fun i => (x i).act) (fun i => Principal.zeroJob (x i).N) :=
  Data.read w

theorem eval (r : ∀ i, Fin (Positions.rows (x i))) (hr : Num Γ (fun i => (r i).val))
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => Elimination.row (x i).N.coords.tests (v i))) :
    Coeff Γ (fun i => Positions.row (x i) (r i) (v i)) := by
  let a := Root.data (z := x) w
  have hv' := Principal.Recorded.eval (source (x := x) w) a v hv
  have h := a.child.endEval (fun i => totalMap (x i))
    (fun i => (x i).last.project (v i)) (product (x := x) w) hv'
  exact Elimination.value_at (cs := fun i => (x i).last.child.coords.tests)
    (x := fun i => composite (x i) (v i)) (j := r) h hr

theorem positive (r : ∀ i, Fin (Positions.rows (x i))) (hr : Num Γ (fun i => (r i).val)) :
    Truth Γ (fun i => useful (x i) (r i)) := by
  let d := source (x := x) w
  let n := fun i => (x i).N.coords.gens.length
  have t := Elimination.all_rows (cs := fun i => (x i).N.coords.tests)
    (xs := fun i => (x i).N.coords.gens) d.width d.basis
  have f := eval (x := fun z : Σ i, Fin (n i) => x z.1) (w.liftFin n)
    (fun z => r z.1) (hr.liftFin n) (fun z => (x z.1).N.coords.gens.get z.2) t
  have a := Truth.num f.num (Coeff.zero (Γ.bindFin n) (fun z => (x z.1).p)).num
  refine Truth.iff (Truth.any (F := fun i j =>
    (Positions.row (x i) (r i) ((x i).N.coords.gens.get j)).val ≠ (0 : ZMod (x i).p).val)
    d.height a.neg) ?_
  intro i
  unfold useful
  simp only [ne_eq,(ZMod.val_injective (x i).p).eq_iff]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,List.get_mem _ j,hj⟩
  · rintro ⟨v,hv,hn⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
    exact ⟨j,hn⟩

theorem index_num : Num Γ (fun i => (Positions.index (x i)).val) := by
  let n := fun i => Positions.rows (x i)
  exact first_num (fun i => found (x i)) (Root.data (z := x) w).child.width
    (positive (x := fun z : Σ i, Fin (n i) => x z.1) (w.liftFin n) Sigma.snd (Num.finIndex Γ n))

theorem seed_eval (v : ∀ i, (x i).N.V)
    (hv : Word Γ (fun i => Elimination.row (x i).N.coords.tests (v i))) :
    Coeff Γ (fun i => seed (x i) (v i)) :=
  eval (x := x) w (fun i => Positions.index (x i)) (index_num (x := x) w) v hv

end GIE.Directions
