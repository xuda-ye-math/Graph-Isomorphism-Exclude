module

public import GIReduce.Graph.Recovery.Square
public import GIMachine.Graph.Rooted.Formula.Vector

@[expose] public section

/-!
# Projecting a numbered witness to its old labels

Read the sign before interpreting the vector. Return an identity vector
for a failed query. Entries of positive replies need no relabeling.
-/

namespace GI.RAM.Recovery

open GI.Recovery Formula

theorem perm_word {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Codec.permutation n).put p =
      (Codec.nat.vector n).put (fun x => (p x).val+1) := by
  change Codec.nat.put (List.ofFn p).length ++ (List.ofFn p).flatMap (Codec.label n).put =
    Codec.nat.put (List.ofFn (fun x => (p x).val+1)).length ++
      (List.ofFn (fun x => (p x).val+1)).flatMap Codec.nat.put
  rw [List.length_ofFn,List.length_ofFn,List.flatMap_def,List.flatMap_def,List.map_ofFn,List.map_ofFn]
  rfl

def image (w : Bits) (j : ℕ) :=
  if w.headD false then field (w.drop 1) (j+1) else j+1

theorem image_eq {n : ℕ} {G : SimpleGraph (Fin n)} {i y : Fin n}
    (a : Reply G i y) (x : Fin n) :
    image ((Codec.answer _).put a.val) x.val = (entry a x).val+1 := by
  rcases a with ⟨_ | p,h⟩
  · rfl
  · change field ((Codec.permutation _).put p) (x.val+1) = _
    rw [perm_word,← Gadget.index_base (m := i.val+1) x,field_vector]
    exact congrArg Nat.succ (label_read p h x)

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem image_num {w : α → Bits} {j : α → ℕ} (hw : Word Γ w) (hj : Num Γ j) :
    Num Γ (fun x => image (w x) (j x)) := by
  let k := hj.add (Num.const Γ 1)
  apply (hw.iteTop (((hw.drop (Num.const _ 1)).field k).ones) k.ones).congr
  intro x
  simp only [image, apply_ite ones]

theorem entry_word {G : ∀ x, SimpleGraph (Fin (n x))} {i y : ∀ x, Fin (n x)}
    (a : ∀ x, Reply (G x) (i x) (y x)) (hn : Num Γ n)
    (hw : Word Γ (fun x => (Codec.answer _).put (a x).val)) :
    Word Γ (fun x => (Codec.permutation _).put (entry (a x))) := by
  simp_rw [perm_word]
  apply Word.vector hn
  exact (image_num (hw.liftFin n) (Num.finIndex _ _)).congr (fun z => image_eq (a z.1) z.2)

end GI.RAM.Recovery
