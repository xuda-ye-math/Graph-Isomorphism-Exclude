module

public import GIMachine.First.Labels.Transform
public import GIReduce.Table.Label.Orbit

@[expose] public section

/-!
# Wire format for rectangular labelled tables

The two side lists store exactly the labels of the rows being visited.
The matrix uses their current order. Its rows may have different index
types from the original table and its two dimensions need not be equal.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

variable {H I J : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    (L : Side H I) (B : Side H J) (c : Grid H I J)

def perms (l : List H) := (Codec.permutation p).list.put (l.map R.action)

def side := (Codec.permutation p).list.put (L.rows.map fun i => R.action (L.label i))

def cell (a : Answer H) :=
  (Faithful.Payload.cosetCodec p).option.put (a.map (GeneratorCoset.project R.action))

def matrix :=
  (Faithful.Payload.cosetCodec p).option.list.list.put
    (L.rows.map fun i => B.rows.map fun j => (c i j).map (GeneratorCoset.project R.action))

def rect := First.Labels.pair (side R L) (First.Labels.pair (side R B) (matrix R L B c))

variable {G : Type} [Group G] {W : Numbered d p G} (S : Fixed.Scope W H)
    (τ : RightAction H (Fin n)) (i : Fin n) (a : Cells H n)

theorem matrix_rows :
    matrix S.base (Label.Orbit.rows S τ i) (Label.Orbit.rows S τ i) a =
      (Packet.matrixCodec p n).put (fun i j => (a i j).map (GeneratorCoset.project S.base.action)) := by
  simp only [matrix,Label.Orbit.rows,Label.Orbit.side,Packet.matrixCodec,Codec.vector,Codec.via,Codec.list,
    List.ofFn_eq_map,List.flatMap_map,List.length_map]

variable {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)} (P : Layer ρ σ)
    {A : Finset (Fin n)} {M K T : Subgroup H} (z : Label.Input ρ A M K T)

def columns (X : RightAction H (Fin n)) :=
  (Packet.columnCodec p n).list.put (R.gens.map (R.action.prod X.toPerm))

def parents := (Codec.nat.vector n).put (fun i => (P.parent i).val)

def shared :=
  Codec.nat.put p ++ (Codec.nat.put n ++ (Codec.nat.put m ++
    First.Labels.pair (parents P) (First.Labels.pair (columns R ρ) (columns R σ))))

def names := First.Labels.pair (perms R z.actors.gens) (perms R z.common.gens)

def input := First.Labels.pair (shared R P) (First.Labels.pair (names R z) (rect R L B c))

end GI.RAM.First.Quartic.Restriction
