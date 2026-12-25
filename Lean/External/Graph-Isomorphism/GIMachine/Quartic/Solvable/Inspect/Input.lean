module

public import GIMachine.Quartic.Solvable.Inspect.Conjugate
public import GIMachine.Quartic.Solvable.Inspect.Address

@[expose] public section

/-!
# Building the exact input of the primitive block selector

Conjugate each numbered label by each ambient generator and locate
its image. The component matrices are kept in the same order as the
source list of labels, including all the spanning rows.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Data

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)
    (s : ∀ i, List (F i).N.G) [∀ i, (listGroup (s i)).Normal]
    (d : Data Γ (fun i => (F i).restrict (s i)))
    [∀ i, IsMulCommutative ((F i).restrict (s i)).ops]
    [∀ i, Finite ((F i).restrict (s i)).ops] [∀ i, DecidableEq ((F i).restrict (s i)).ops]
    [∀ i, IsReduced ((F i).restrict (s i)).ops] [∀ i, Fintype (Label ((F i).restrict (s i)).ops)]
    [∀ i, Nontrivial (Label ((F i).restrict (s i)).ops)]

include d

theorem pieceRows : Word Γ (fun i => ((F i).system (s i)).rows) := by
  let U := fun i => (F i).restrict (s i)
  let n := fun i => (U i).pieces.length
  have k : Num Γ n := d.orderedOperators.cardinal.congr
    (fun i => (GI.RAM.Quartic.Inspect.size (U i).opData).symm)
  have w := (d.liftFin n).labelAt Sigma.snd (Num.finIndex Γ n)
  exact Affine.collect (X := fun i => Label (U i).ops) Codec.nat.list.list
    (fun i => (U i).pieces) (fun i b => ((F i).N.partRows b).map (F i).values) k
    ((d.liftFin n).opImages (fun z => ((U z.1).pieces.get z.2).val) w)

include h

theorem pieceAction (g : ∀ i, (F i).N.G) (hg : Scan.Table Γ (fun i => (F i).act (g i))) :
    Scan.Table Γ (fun i => ((F i).system (s i)).act (g i)) := by
  let U := fun i => (F i).restrict (s i)
  let k := fun i => Fintype.card (Label (U i).ops)
  let b := fun z : Σ i, Fin (k i) => (U z.1).address.symm z.2
  have w := (d.liftFin k).lookup Sigma.snd (Num.finIndex Γ k)
  have v := (h.liftFin k).movePiece (fun z => s z.1) (d.liftFin k) (fun z => g z.1)
    (hg.liftFin k) b w
  exact Scan.table (k := k) (p := fun i => ((F i).system (s i)).act (g i))
    d.orderedOperators.cardinal ((d.liftFin k).locate
      (fun z => (F z.1).movePiece (s z.1) (g z.1) (b z)) v)

theorem blockInput : Blocks.Input Γ (fun i => (F i).system (s i)) := by
  refine ⟨h,d.orderedOperators.cardinal,?_,pieceRows s d⟩
  let n := fun i => (F i).N.gens.length
  have w := (h.liftFin n).generatorAt Sigma.snd (Num.finIndex Γ n)
  exact Atom.Probe.mapTables (l := fun i => (F i).N.gens)
    (n := fun i => ((F i).system (s i)).k) (fun i => ((F i).system (s i)).act) h.count
    ((h.liftFin n).pieceAction (fun z => s z.1) (d.liftFin n)
      (fun z => (F z.1).N.gens.get z.2) w)

end GI.RAM.First.Quartic.Inflation.Solvable.Data
