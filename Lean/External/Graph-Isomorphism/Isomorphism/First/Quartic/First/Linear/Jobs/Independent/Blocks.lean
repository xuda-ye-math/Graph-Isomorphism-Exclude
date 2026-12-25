module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Route
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Directions

@[expose] public section

/-!
# The ordered columns of the independent system

The first two blocks coincide in the two columns. The last block
visits active outputs in order, reads the algebra at the source and
applies the route letter to form the second column. The row lists
may have unequal lengths, so their counts are added before packing.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent
open GI.FiniteAlgebra (Coordinates)

theorem collectRows {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {cs : ∀ i, List (V i →ₗ[ZMod (p i)] ZMod (p i))}
    {X : α → Type} (l : ∀ i, List (X i)) (f : ∀ i, X i → List (V i))
    (hl : Num Γ (fun i => (l i).length))
    (hw : Word (Γ.bindFin fun i => (l i).length)
      (fun j => Elimination.rows (cs j.1) (f j.1 ((l j.1).get j.2)))) :
    Word Γ (fun i => Elimination.rows (cs i) ((l i).flatMap (f i))) := by
  refine Elimination.flatRows l f hl ?_ hw
  apply (Num.sumFin hl (f := fun i j => (f i ((l i).get j)).length)
    (Elimination.count hw)).congr
  intro i
  rw [List.length_flatMap,← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (l i) (fun x => (f i x).length))

namespace Point

variable {d : ℕ} (z : Point d) (w : Route z.C.activePerm)

def scalarRows := (Coordinates.fromBasis z.M.commutantBasis).gens.map
  (z.M.action.commutant z.M.opBasis).val

def passiveRows := z.C.lineSlots.flatMap fun j => z.C.slotRows j.val
def fixedRows := z.scalarRows ++ z.passiveRows

def sourceRows := z.C.activeRows.flatMap fun x => z.C.activeAlgebra (w.source x)
def imageRows := z.C.activeRows.flatMap fun x =>
  (z.C.activeAlgebra (w.source x)).map (z.M.action.onEnd.act (w.letter x))

theorem scalar_eq :
    (List.finRange z.M.scalarDegree).map (fun i => (z.M.scalarOperators i).val) =
      z.scalarRows := by
  unfold scalarRows
  simp only [Coordinates.fromBasis]
  erw [List.map_map]
  rfl

private theorem unchanged {X : Type} (v : List X) : v.map (fun x => x) = v :=
  List.map_id v

theorem input_eq :
    (z.C.independentPairs w).map Prod.fst = z.fixedRows ++ z.sourceRows w := by
  simp only [GI.Vector.Affine.Frame.Chief.independentPairs,List.map_append,List.map_flatMap,
    List.map_map,Function.comp_def,fixedRows,passiveRows,sourceRows,
    List.ofFn_eq_map,unchanged,z.scalar_eq]

theorem output_eq :
    (z.C.independentPairs w).map Prod.snd = z.fixedRows ++ z.imageRows w := by
  simp only [GI.Vector.Affine.Frame.Chief.independentPairs,List.map_append,List.map_flatMap,
    List.map_map,Function.comp_def,fixedRows,passiveRows,imageRows,
    List.ofFn_eq_map,unchanged,z.scalar_eq]

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
