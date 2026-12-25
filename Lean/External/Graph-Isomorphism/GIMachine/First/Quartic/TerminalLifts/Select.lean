module

public import GIMachine.First.Listed.Pack.Word
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# One indexed list of selected cells

Columns are read with the same inverse permutation convention as the
listed stack packer. The scoped intersection consumes the cells in
their original order with a count prefix.
-/

namespace GI.RAM.First.Quartic.TerminalLifts

open GI.Tables GI.Faithful Formula GI.RAM.First.Listed.Pack

def selection (w : Bits) (i : ℕ) :=
  Codec.nat.put (arity w) ++
    (List.range (arity w)).flatMap (fun j => read (degree w) (arity w) w i j)

theorem selection_word {α : Type} {Γ : Context α} {w : α → Bits} {i : α → ℕ}
    (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun x => selection (w x) (i x)) := by
  have p := degree_num hw
  have q := arity_num hw
  have row := read_word p.lift q.lift hw.lift hi.lift (Num.index Γ)
  have body := Word.tabulate' q row
  have out := q.put.append body
  exact out

theorem selection_eq {G : Type} [Group G] {n m d p : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d p G) (P : Layer ρ σ) (a : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G) (l : List (σ.stabilizer a)) (i : Fin l.length) :
    selection (First.Listed.source R P a c u l) i.val =
      First.Listed.Merge.stream R (P.selected a c u (l.get i)) := by
  let f := fun x => c x (ρ.act x ((l.get i).val * u))
  have hp : degree (First.Listed.source R P a c u l) = p :=
    degree_eq (pairs R P a l) (Blocks.raw R P a c u)
  have hq : arity (First.Listed.source R P a c u l) = (P.children a).points.length :=
    arity_eq (pairs R P a l) (Blocks.raw R P a c u)
  have rows := Meet.produce_list
    (fun j => read p (P.children a).points.length (First.Listed.source R P a c u l) i.val j)
    (P.children a).points (fun x => First.Listed.wire R (f x)) (read_eq R P a c u l i)
  rw [selection,hp,hq,rows,First.Listed.Merge.stream_eq,Layer.selected,List.length_map,
    List.flatMap_map]
  rfl

end GI.RAM.First.Quartic.TerminalLifts
