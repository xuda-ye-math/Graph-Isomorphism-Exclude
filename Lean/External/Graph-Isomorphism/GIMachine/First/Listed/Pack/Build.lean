module

public import GIMachine.First.Listed.Pack.Read

@[expose] public section

/-!
# Nested stacks for the listed trials

The target columns in the raw block are already in transported order.
Since a right action is represented by inverse permutations, we select
the preimage of each child under the listed column. Only the inner
stack reverses the order of the records.
-/

namespace GI.RAM.First.Listed.Pack

open GI.Faithful GI.Tables Formula

def read (p q : ℕ) (w : Bits) (i j : ℕ) :=
  Restrict.cell p q (matrix p q w) j (Blocks.inverse q (column p q w i) j)

def inner (p q : ℕ) (w : Bits) (i : ℕ) :=
  ((List.range q).flatMap fun j => (Driver.frame (read p q w i j)).reverse).reverse

def build (w : Bits) :=
  Codec.nat.put (degree w) ++ (Codec.nat.put (field w 0) ++
    (List.range (field w 0)).flatMap fun i => Driver.frame (inner (degree w) (arity w) w i))

theorem reverse_flat {α : Type} (l : List α) (f : α → Bits) :
    (l.flatMap fun x => (f x).reverse).reverse = l.reverse.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.reverse_append,List.reverse_reverse,ih,List.reverse_cons,
      List.flatMap_append,List.flatMap_singleton]

variable {G : Type} [Group G] {d p n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d p G) (P : Layer ρ σ) (a : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G) (l : List (σ.stabilizer a))

def pairs := l.map (fun z => (R.action z.val,(P.children a).action.toPerm z))

theorem image_eq (i : Fin l.length) (j : (P.children a).Index) :
    column p (P.children a).points.length (source R P a c u l) i.val j.val =
      ((P.children a).action.toPerm (l.get i) j).val := by
  have hi : i.val < (pairs R P a l).length := by simp [pairs]
  exact (column_eq (pairs R P a l) (Blocks.raw R P a c u) ⟨i.val,hi⟩ j).trans (by simp [pairs])

theorem table_eq :
    matrix p (P.children a).points.length (source R P a c u l) =
      (Packet.matrixCodec p (P.children a).points.length).put (Blocks.raw R P a c u).cells :=
  matrix_eq (pairs R P a l) (Blocks.raw R P a c u)

theorem read_eq (i : Fin l.length) (j : (P.children a).Index) :
    read p (P.children a).points.length (source R P a c u l) i.val j.val =
      wire R (c ((P.children a).atRow j) (ρ.act ((P.children a).atRow j) ((l.get i).val*u))) := by
  let q := (P.children a).points.length
  let k := ((P.children a).action.toPerm (l.get i))⁻¹ j
  have h : ρ.act ((P.children a).atRow k) u =
      ρ.act ((P.children a).atRow j) ((l.get i).val*u) := by
    rw [show k = _ from RightAction.inv_toPerm_apply _ _ _,
      (P.children a).equivariant,RightAction.comap_act,ρ.act_mul]
    rfl
  rw [read,Blocks.inverse_eq _ _ (image_eq R P a c u l i),table_eq,← h]
  exact Restrict.cell_eq ⟨p,q,[],(Blocks.raw R P a c u).cells⟩ j k

theorem inner_eq (i : Fin l.length) :
    inner p (P.children a).points.length (source R P a c u l) i.val =
      bundle R (P.selected a c u (l.get i)) := by
  let f := fun x => c x (ρ.act x ((l.get i).val*u))
  have row := Meet.produce_list
    (fun j => (Driver.frame (read p (P.children a).points.length (source R P a c u l)
      i.val j)).reverse) (P.children a).points
    (fun x => (Driver.frame (wire R (f x))).reverse) (fun j =>
      congrArg (fun b => (Driver.frame b).reverse) (read_eq R P a c u l i j))
  rw [inner,row,reverse_flat _ (fun x => Driver.frame (wire R (f x))),bundle,Layer.selected,
    ← List.map_reverse,List.flatMap_map]

theorem build_eq : build (source R P a c u l) = packet R (P.selected a c u) l := by
  have hp : degree (source R P a c u l) = p := degree_eq (pairs R P a l) (Blocks.raw R P a c u)
  have hq : arity (source R P a c u l) = (P.children a).points.length :=
    arity_eq (pairs R P a l) (Blocks.raw R P a c u)
  have hm : field (source R P a c u l) 0 = l.length :=
    (count_eq (pairs R P a l) (Blocks.raw R P a c u)).trans (List.length_map _)
  rw [build,hp,hq,hm,packet,trials]
  apply congrArg (List.append _)
  apply congrArg (List.append _)
  exact Meet.produce_list _ l _ fun i => congrArg Driver.frame (inner_eq R P a c u l i)

end GI.RAM.First.Listed.Pack
