module

public import GIMachine.Quartic.Affine.Digit.Color
public import GIMachine.First.Wreath.Greedy.TransitionWord
public import GIMachine.First.Restrict.Assemble

@[expose] public section

/-!
# Matching the two digit markings

A cell of degree zero carries exactly the presence of an edge.
This permits direct reuse of the ordered matching walk. The result
has the transpositions of the source coloring and the inverse of
the permutation returned by the walk.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.Tables GI.Vector.Affine.Digit Blocks.Greedy

def flag (b : Bool) : Option (GeneratorCoset (Perm 0)) := if b then some ⟨[],1⟩ else none

def grid {n : ℕ} (s t : Fin n → Bool) : Instance where
  degree := 0
  arity := n
  input := {
    shift := 1
    ambient := []
    stabilizers := []
    cells := fun i j => flag (edge s t i j) }

theorem grid_edge {n : ℕ} (s t : Fin n → Bool) : (grid s t).edge = edge s t := by
  funext i j
  change (flag (edge s t i j)).isSome = _
  cases edge s t i j <;> rfl

variable {α : Type} {Γ : Context α} {n : α → ℕ} {s t : ∀ a, Fin (n a) → Bool}

theorem grid_cells (hn : Num Γ n) (hs : Colors Γ s) (ht : Colors Γ t) :
    Word Γ (fun a => (grid (s a) (t a)).matrix) := by
  let k := fun z : Σ a, Fin (n a) => n z.1
  let c := (Payload.cosetCodec 0).option
  have hx := Num.liftFin hs k
  have hy := right_color ht
  apply Restrict.vector_word (c := fun a => c.vector (n a))
    (f := fun a i j => flag (edge (s a) (t a) i j)) hn
  apply Restrict.vector_word (c := fun _ => c)
    (f := fun z j => flag (edge (s z.1) (t z.1) z.2 j)) (hn.liftFin n)
  apply (Word.iteEq hx hy (Word.const _ (c.put (flag true)))
    (Word.const _ (c.put (flag false)))).congr
  intro z
  simp only [edge]
  cases s z.1.1 z.1.2 <;> cases t z.1.1 z.2 <;> rfl

theorem walk (hn : Num Γ n) (hs : Colors Γ s) (ht : Colors Γ t) :
    Word Γ (fun a => state (n a) (Matching.walk (edge (s a) (t a)) (List.finRange (n a)) 1)) := by
  have h : Word Γ (fun a => (grid (s a) (t a)).wire) :=
    (Word.const _ (Codec.nat.put 0)).append (hn.put.append
      ((Word.const _ ((Codec.permutation 0).put 1)).append
      ((Word.bit _ false).append ((Word.bit _ false).append (grid_cells hn hs ht)))))
  apply (walk_word (v := fun a => grid (s a) (t a)) h).congr
  intro a
  rw [trace, grid_edge]
  exact congrArg (state (n a)) (rounds_eq (edge (s a) (t a)))

theorem match_perm {y : ∀ a, Option (Perm (n a))} (hn : Num Γ n)
    (hw : Word Γ (fun a => state (n a) (y a))) :
    Scan.Table Γ (fun a => (y a).getD 1) := by
  apply Word.congr (hw.iteTop (current_word hw) (Scan.Table.identity hn))
  intro a
  dsimp only
  cases y a with
  | none => rfl
  | some g => exact current_active _ _

theorem align_word (hn : Num Γ n) (hs : Colors Γ s) (ht : Colors Γ t) :
    Word Γ (fun a => Meet.tag (align (s a) (t a))) := by
  have hw := walk hn hs ht
  have hp := (match_perm hn hw).inv hn
  have hc := color_word hn hs
  apply (hw.iteTop ((Word.bit _ true).append (Word.append hc hp)) (Word.bit _ false)).congr
  intro a
  simp only [align]
  cases Matching.walk (edge (s a) (t a)) (List.finRange (n a)) 1 <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine.Digit
