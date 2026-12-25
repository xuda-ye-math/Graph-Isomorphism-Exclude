module

public import GIMachine.First.Affine.Upper.Slice

@[expose] public section

/-!
# Constructing an orbit packet from its index

The roster passes use only the two action columns. Each matrix
coordinate is a lookup in that roster followed by a lookup in the
original matrix.
-/

namespace GI.RAM.First.Affine.Upper.Slice

open GI.Tables Formula Restrict

variable {α : Type} {Γ : Context α} {y : α → Slice}
    (h : Word Γ (fun i => (y i).source.encode)) (hi : Num Γ (fun i => (y i).job.center))

include h hi in
theorem points : Word Γ (fun i => Codec.nat.list.put (y i).job.points) := by
  apply (roster_word h hi ?_).congr
  · exact fun i => congrArg Codec.nat.list.put (y i).same_roster
  · intro i k
    rw [(y i).same_rounds]
    exact (y i).job.small k

include h hi in
theorem rows : Num Γ (fun i => (y i).job.raw.rows) :=
  (count_num (points h hi)).congr (fun i => (y i).job.rows)

include h hi in
theorem entry {u v : ∀ i, Fin (y i).job.raw.rows}
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Word Γ (fun i => (Faithful.Payload.cosetCodec (y i).job.source.degree).option.put
      ((y i).grid (u i) (v i))) :=
  select_word h (u := fun i => (y i).job.old (u i)) (v := fun i => (y i).job.old (v i))
    (atIndex_num (points h hi) hu) (atIndex_num (points h hi) hv)

include h hi in
theorem row {u : ∀ i, Fin (y i).job.raw.rows} (hu : Num Γ (fun i => (u i).val)) :
    Word Γ (fun i => ((Faithful.Payload.cosetCodec (y i).job.source.degree).option.vector
      (y i).job.raw.rows).put ((y i).grid (u i))) := by
  let m := fun i => (y i).job.raw.rows
  apply vector_word (c := fun i => (Faithful.Payload.cosetCodec (y i).job.source.degree).option)
    (f := fun i => (y i).grid (u i)) (rows h hi)
  exact entry (Γ := Γ.bindFin m) (y := fun z => y z.1) (h.liftFin m) (hi.liftFin m)
    (u := fun z => u z.1) (v := Sigma.snd) (hu.liftFin m) (Num.finIndex Γ m)

include h hi in
theorem matrix : Word Γ (fun i => (Packet.matrixCodec (y i).job.source.degree (y i).job.raw.rows).put
    (y i).grid) := by
  let m := fun i => (y i).job.raw.rows
  apply vector_word (c := fun i =>
    (Faithful.Payload.cosetCodec (y i).job.source.degree).option.vector (m i))
    (f := fun i => (y i).grid) (rows h hi)
  exact row (Γ := Γ.bindFin m) (y := fun z => y z.1) (h.liftFin m) (hi.liftFin m)
    (u := Sigma.snd) (Num.finIndex Γ m)

include h hi in
theorem word : Word Γ (fun i => (y i).output) := by
  have cols := (pairList_word h (points h hi)).congr (fun i => (y i).same_columns)
  exact (degree_num h).put.append ((rows h hi).put.append (cols.append (matrix h hi)))

end GI.RAM.First.Affine.Upper.Slice
