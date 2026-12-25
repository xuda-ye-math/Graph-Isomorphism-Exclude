module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Relative
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Reorder

@[expose] public section

/-!
# The ordered correction word survives an independent numbering of the chart
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Restore

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module


open GI.FiniteAlgebra.Dispatch GI.Tables

private theorem include_reply {m : ℕ} {G H : Type} [Group G] [Group H]
    (u : G →* Perm m) (f : H →* G) (a : Answer H) :
    Solvable.reply u (Result.shift f 1 a) = Solvable.reply (u.comp f) a := by
  cases a with
  | none => rfl
  | some b =>
    simp only [Solvable.reply,Result.shift,Option.map_some,GeneratorCoset.project,
      Payload.cosetCodec,Codec.pair,Codec.option,Codec.via,List.map_map,MonoidHom.comp_apply,
      mul_one,Function.comp_def]
    rfl

variable {p d m n b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (u : N.G →* Perm m)
    (C : GI.Vector.Affine.Frame.Coordinate.Chart N) (e : Fin n ≃ Fin C.count)
    (x : N.VectorPair) (i : Fin n) (L : C.Local x (e i) b)

theorem reordered :
    Solvable.reply (u.comp (C.labels.stabilizer (e i)).subtype) L.reply =
    Solvable.reply (u.comp ((C.reordered e).labels.stabilizer i).subtype)
      (C.reorderedLocal e x i L).reply := by
  rw [← include_reply,← include_reply,C.reorderedLocal_shift]

end GI.RAM.First.Quartic.Inflation.Affine.Restore
