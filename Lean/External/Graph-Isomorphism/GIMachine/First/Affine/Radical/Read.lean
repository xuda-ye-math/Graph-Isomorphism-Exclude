module

public import GIMachine.First.Affine.Radical.Frame

@[expose] public section

/-!
# Reading and updating the radical frame

The two leading nodes are counted permutation lists. The remaining
word is a counted list of the same kind of lists. A restart writes
the empty marker list. A new column changes its count and prepends
one node while preserving the existing order.
-/

namespace GI.RAM.First.Affine.RadicalRun

open Formula GI.Tables.Fixed

variable {d k a : ℕ} {x : ImageTask d k}

def restart (U : Node x) := node (Node.top x) ++ (node U ++ [false])

def record (s : Radical.State x a) (K U : Node x) :=
  node K ++ (node s.base ++ (Codec.permutation x.b).list.list.put (visible U :: markers s))

def tail (s : Radical.State x a) := (Codec.permutation x.b).list.list.put (markers s)

section Words

variable {α : Type} {Γ : Context α} {d k : α → ℕ}
  {x : ∀ i, ImageTask (d i) (k i)} {s : ∀ i, Radical.State (x i) a}
  {K U : ∀ i, Node (x i)}

theorem separate (hn : Num Γ (fun i => (x i).b)) (hw : Word Γ (fun i => frame (s i))) :
    Image.Given Γ x (fun i => (s i).current) ∧ Word Γ (fun i => profile (s i)) :=
  Refine.split_node (U := fun i => (s i).current) hn hw

theorem parts (hn : Num Γ (fun i => (x i).b)) (hw : Word Γ (fun i => frame (s i))) :
    Image.Given Γ x (fun i => (s i).current) ∧
    Image.Given Γ x (fun i => (s i).base) ∧ Word Γ (fun i => tail (s i)) := by
  obtain ⟨hc,hp⟩ := separate hn hw
  exact ⟨hc,Refine.split_node (U := fun i => (s i).base) hn hp⟩

theorem restart_word (h : Image.Data Γ x) (hu : Image.Given Γ x U) :
    Word Γ (fun i => restart (U i)) :=
  Word.append h.ambient (Word.append hu (Word.bit _ false))

theorem start (h : Image.Data Γ x) :
    Word Γ (fun i => frame (Radical.State.initial (x i) a)) :=
  restart_word h (Image.Data.bottom Γ x)

theorem record_word (hk : Image.Given Γ x K) (hu : Image.Given Γ x U)
    (hb : Image.Given Γ x (fun i => (s i).base)) (ht : Word Γ (fun i => tail (s i))) :
    Word Γ (fun i => record (s i) (K i) (U i)) := by
  have count : Num Γ (fun i => (markers (s i)).length) :=
    ht.headField.congr (fun _ => field_zero _ _)
  have rows : Word Γ (fun i => (markers (s i)).flatMap (Codec.permutation (x i).b).list.put) :=
    (ht.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  exact Word.append hk (Word.append hb
    ((count.add (Num.const _ 1)).put.append (Word.append hu rows)))

end Words

end GI.RAM.First.Affine.RadicalRun
