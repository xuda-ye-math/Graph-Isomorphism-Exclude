module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Coordinates
public import Isomorphism.First.Alternative.Short.Number.Row

@[expose] public section

/-!
# Reading a single wreath block in either numbering

There is one block, so the outer permutation is the identity. The
ordinary replay uses the original base points, whereas the layered
solver additionally includes the point for the unique block.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful

variable {α : Type} {Γ : Context α} (x : α → Sample)

theorem points (hn : Num Γ (fun i => (x i).j.degree)) :
    Num Γ (fun i => (x i).t.points) :=
  (Num.const Γ 1).add ((Num.const Γ 1).mul hn)

theorem toFull (g : ∀ i, (x i).t.Source)
    (hn : Num Γ (fun i => (x i).j.degree))
    (hg : Scan.Table Γ (fun i => (x i).base (g i))) :
    Scan.Table Γ (fun i => (x i).t.faithful (g i)) := by
  let q := fun _ : α => 1
  apply ShortRead.row_table (q := q) (fun i => (x i).j.numbered) g hn (Num.const Γ 1)
  refine ⟨Word.congr (Scan.Table.identity (Num.const Γ 1)) ?_, Word.congr (hg.liftFin q) ?_⟩
  · intro i
    exact congrArg (Codec.permutation 1).put (Subsingleton.elim _ _)
  · intro z
    have h : (0 : Fin 1) = z.2 := Subsingleton.elim _ _
    exact congrArg (fun k : Fin 1 => (Codec.permutation (x z.1).j.degree).put
      ((x z.1).j.cover.group.subtype ((g z.1).base k))) h

theorem toBase (g : ∀ i, (x i).t.Source)
    (hn : Num Γ (fun i => (x i).j.degree))
    (hg : Scan.Table Γ (fun i => (x i).t.faithful (g i))) :
    Scan.Table Γ (fun i => (x i).base (g i)) :=
  QuarticProjection.Listed.Anchor.local_table (q := fun _ => 1)
    (fun i => (x i).j.numbered) g (fun _ => 0) (Num.const Γ 1) hn (Num.const Γ 0) hg

theorem base_injective (a : Sample) : Function.Injective a.base := by
  change Function.Injective (a.j.cover.group.subtype.comp (Tables.Pair.base a.j.cover.group))
  intro u v h
  have h₀ : u.base 0 = v.base 0 := a.j.cover.group.subtype_injective h
  apply Wreath.ext _ (Subsingleton.elim _ _)
  exact funext fun i => (congrArg u.base (Subsingleton.elim i 0)).trans
    (h₀.trans (congrArg v.base (Subsingleton.elim 0 i)))

end GI.Quartic.Large.Linear.Engine.Pairs
