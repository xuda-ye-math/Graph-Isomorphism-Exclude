module

public import GIMachine.Quartic.Solvable.Multiplicative.Arithmetic
public import GIMachine.First.Labels.Transform
public import Mathlib.Data.List.TakeDrop

@[expose] public section

/-!
# Selecting the first generator of greatest primary order

The list is read from right to left. Replacing the current choice on
a tie preserves the exact convention of the recursive selection.
The empty suffix has the identity as its initial choice.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula GI.FiniteAlgebra.Transport

variable {α : Type} {Γ : Context α} {n : α → ℕ}

def reverseIndex {k : ℕ} (i : Fin k) : Fin k := ⟨k-(i.val+1),by omega⟩

theorem reversed {w : ∀ a, Fin (n a) → Bits} (hn : Num Γ n)
    (h : Word (Γ.bindFin n) (fun z => w z.1 z.2)) :
    Word (Γ.bindFin n) (fun z => w z.1 (reverseIndex z.2)) := by
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact get_word (Γ := Γ.bindFin n) (n := fun z => n z.1) (w := fun z => w z.1) (h.weaken (extend inc n))
    (fun z => reverseIndex z.2)
    ((hn.liftFin n).sub ((Num.finIndex Γ n).add (Num.const _ 1)))

private theorem drop_step {X Y : Type} (l : List X) (f : X → Y) (i : Fin l.length) :
    (l.drop (l.length-(i.val+1))).map f =
      f (l.get (reverseIndex i)) :: (l.drop (l.length-i.val)).map f := by
  have he : l.length-i.val = (reverseIndex i).val+1 := by
    dsimp only [reverseIndex]
    omega
  rw [he,← List.map_cons,List.cons_get_drop_succ]
  rfl

theorem select_word {X Y : α → Type} [∀ a, One (Y a)] {A B : α → ℕ}
    (l : ∀ a, List (X a)) (f : ∀ a, X a → Y a) (score : ∀ a, Y a → ℕ)
    (code : ∀ a, Y a → Bits)
    (hn : Num Γ (fun a => (l a).length)) (ha : Num Γ A) (hb : Num Γ B)
    (small : ∀ a x, x ∈ l a → score a (f a x) ≤ A a)
    (bound : ∀ a y, (code a y).length ≤ B a)
    (start : ∀ a, score a 1 = 1) (unit : Word Γ (fun a => code a 1))
    (hs : Num (Γ.bindFin (fun a => (l a).length))
      (fun z => score z.1 (f z.1 ((l z.1).get z.2))))
    (hc : Word (Γ.bindFin (fun a => (l a).length))
      (fun z => code z.1 (f z.1 ((l z.1).get z.2)))) :
    Num Γ (fun a => score a (selectMax (score a) ((l a).map (f a)))) ∧
      Word Γ (fun a => code a (selectMax (score a) ((l a).map (f a)))) := by
  let k := fun a => (l a).length
  let best := fun a i => selectMax (score a) (((l a).drop (k a-i)).map (f a))
  let record := fun a y => Codec.nat.put (score a y) ++ code a y
  let w := fun a i => record a (best a i)
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  have ini : Word Γ (fun a => w a 0) := by
    apply ((Num.const Γ 1).put.append unit).congr
    intro a
    simp only [w,record,best,k,Nat.sub_zero,List.drop_length,List.map_nil,selectMax,start]
  have next : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    have prev : Word Δ (fun z => w z.1 z.2.val) := Word.input Δ none
    let y := fun z : Σ a, Fin (k a) => f z.1 ((l z.1).get (reverseIndex z.2))
    have candidate : Word Δ (fun z => record z.1 (y z)) := by
      have h := reversed (w := fun a i => record a (f a ((l a).get i))) hn (hs.put.append hc)
      exact h.pull id some (fun _ _ => rfl)
    have old : Num Δ (fun z => score z.1 (best z.1 z.2.val)) :=
      prev.headField.congr fun _ => field_zero _ _
    have fresh : Num Δ (fun z => score z.1 (y z)) :=
      candidate.headField.congr fun _ => field_zero _ _
    apply (Word.iteLe old fresh candidate prev).congr
    intro z
    dsimp only [w,best,k,y]
    rw [drop_step _ _ z.2]
    simp only [selectMax]
    split <;> rfl
  have sz (a : α) (i : ℕ) (_ : i ≤ k a) : (w a i).length ≤ A a + 2 + B a := by
    have h : score a (best a i) ≤ A a + 1 := by
      unfold best
      rcases selectMax_mem (score a) (((l a).drop (k a-i)).map (f a)) with e | he
      · rw [e,start]
        omega
      obtain ⟨x,hx,e⟩ := List.mem_map.mp he
      rw [← e]
      exact (small a x (List.mem_of_mem_drop hx)).trans (Nat.le_succ _)
    unfold w record
    rw [List.length_append,Codec.nat_length]
    exact Nat.add_le_add (Nat.succ_le_succ h) (bound _ _)
  have res := Word.iterateFin (v := w) ini hn next ((ha.add (Num.const _ 2)).add hb) sz
  apply Labels.readNat
  apply res.congr
  intro a
  simp only [w,best,record,k,Nat.sub_self,List.drop_zero]

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
