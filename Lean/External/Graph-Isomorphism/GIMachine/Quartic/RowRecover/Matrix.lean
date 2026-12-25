module

public import GIReduce.Bound.Ordinary.Linked.Answer
public import GIMachine.First.Restrict.Select
public import GIMachine.Quartic.Aligned.Joined.Control

@[expose] public section

/-!
# The matrix of covering-group entries in a focused comparison

Rows and columns appear in finite index order. Both lengths are
explicit, so the wire also covers an empty set of rows. Each cell
uses the same tag and numbered coset as a single reply.
-/

namespace GI.RAM.Quartic.Focus

open Formula GI.Faithful GI.Faithful.Linked

def grid {G : Type} [Group G] {d m k : ℕ} (R : Numbered d m G)
    (M : Fin k → Fin k → Answer G) :=
  (Tables.Packet.matrixCodec m k).put fun i j => (M i j).map (GeneratorCoset.project R.action)

def matrix {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    (t : Linked.Input d m s k n G Q) (M : Fin k → Fin k → Answer G) :=
  grid t.coverNumbered M

variable {α : Type} {Γ : Context α} {G Q : α → Type}
    [∀ a, Group (G a)] [∀ a, Group (Q a)] {d m s k n : α → ℕ}
    {R : ∀ a, Numbered (d a) (m a) (G a)}
    {t : ∀ a, Linked.Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    {M : ∀ a, Fin (k a) → Fin (k a) → Answer (G a)}

theorem grid_cell (hm : Num Γ m) (hk : Num Γ k)
    (hw : Word Γ (fun a => grid (R a) (M a))) (i j : ∀ a, Fin (k a))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => QuarticJoined.reply (R a) (M a (i a) (j a))) :=
  (First.Restrict.cell_word hm hk hw hi hj).congr fun a =>
    First.Restrict.cell_eq ⟨m a,k a,[],fun x y =>
      (M a x y).map (GeneratorCoset.project (R a).action)⟩ (i a) (j a)

theorem cell_word (hm : Num Γ m) (hk : Num Γ k)
    (hw : Word Γ (fun a => matrix (t a) (M a))) (i j : ∀ a, Fin (k a))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => QuarticJoined.reply (t a).coverNumbered (M a (i a) (j a))) :=
  grid_cell (R := fun a => (t a).coverNumbered) (M := M) hm hk hw i j hi hj

theorem vector_word {X : α → Type} {c : ∀ a, Codec (X a)}
    {v : ∀ a, Fin (k a) → X a} (hk : Num Γ k)
    (hw : Word (Γ.bindFin k) (fun z => (c z.1).put (v z.1 z.2))) :
    Word Γ (fun a => ((c a).vector (k a)).put (v a)) := by
  apply (hk.put.append
    (Word.tabulateFin hk (f := fun a i => (c a).put (v a i)) hw)).congr
  intro a
  change _ = Codec.nat.put (List.ofFn (v a)).length ++ (List.ofFn (v a)).flatMap (c a).put
  rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
  rfl

theorem grid_word (hk : Num Γ k)
    (hw : Word ((Γ.bindFin k).bindFin (fun z => k z.1))
      (fun z => QuarticJoined.reply (R z.1.1) (M z.1.1 z.1.2 z.2))) :
    Word Γ (fun a => grid (R a) (M a)) := by
  apply vector_word (c := fun a => (Payload.cosetCodec (m a)).option.vector (k a))
    (v := fun a i j => (M a i j).map (GeneratorCoset.project (R a).action)) hk
  exact vector_word (c := fun z => (Payload.cosetCodec (m z.1)).option)
    (v := fun z j => (M z.1 z.2 j).map (GeneratorCoset.project (R z.1).action))
    (hk.liftFin k) hw

theorem matrix_word (hk : Num Γ k)
    (hw : Word ((Γ.bindFin k).bindFin (fun z => k z.1))
      (fun z => QuarticJoined.reply (t z.1.1).coverNumbered (M z.1.1 z.1.2 z.2))) :
    Word Γ (fun a => matrix (t a) (M a)) :=
  grid_word (R := fun a => (t a).coverNumbered) (M := M) hk hw

end GI.RAM.Quartic.Focus
