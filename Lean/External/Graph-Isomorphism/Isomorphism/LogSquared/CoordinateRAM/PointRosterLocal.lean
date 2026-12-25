module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterBlocks

@[expose] public section

/-! # Tabulate local multipliers in the original covering group order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

theorem singles (h : CoverTests Γ x) (j : ∀ i, (x i).Site)
    (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((x i).coverAt ((x i).axis (j i))).map fun g =>
      (x i).fullAction ((x i).D.lifted.single ((x i).axis (j i)) g)) := by
  let l := fun i => (x i).coverAt ((x i).axis (j i))
  let n := fun i => (l i).length
  have hn : Num Γ n := (h.spans (e := id) ⟨id,fun _ _ => rfl⟩ j hj).congr
    fun i => (x i).coverLength (j i)
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let v : ∀ z : Σ i, Fin (n i), (x z.1).Cell :=
    fun z => ⟨j z.1,z.2.cast ((x z.1).coverLength (j z.1)).symm⟩
  have t := (h.pull inc).lone v ⟨hj.liftFin n,Num.finIndex Γ n⟩
  apply Atom.Probe.mapTables (l := l) _ hn
  apply Word.congr t
  intro z
  simp only [lone,v,liftRow,Fin.cast_cast,Fin.cast_refl,id_eq]
  rfl

abbrev block (a : PointBoard) (z : a.X) :=
  (a.coverAt z).map (a.D.lifted.single z) ++ a.D.lifted.fiberList (a.A.color z) a.positions

private theorem block_eq {A B C : Type} (l : List A) (f : A → B) (u : List B) (g : B → C) :
    l.map (fun a => g (f a)) ++ u.map g = (l.map f ++ u).map g := by
  rw [List.map_append,List.map_map]
  rfl

theorem blockTables (h : CoverTests Γ x) (c : CutRow.Colors Γ x) (s : CutRow.SameColors Γ x)
    (j : ∀ i, (x i).Site) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (block (x i) ((x i).axis (j i))).map (x i).fullAction) := by
  have w := outerGenerators h.toLengths c s (fun i => (x i).axis (j i))
    (hj.congr fun i => (axis_rank (x i) (j i)).symm)
  apply Word.congr ((singles h j hj).append w)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (block_eq ((x i).coverAt ((x i).axis (j i))) ((x i).D.lifted.single ((x i).axis (j i)))
      ((x i).D.lifted.fiberList ((x i).A.color ((x i).axis (j i))) (x i).positions)
      (x i).fullAction)

end RosterRead
end PointBoard
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
