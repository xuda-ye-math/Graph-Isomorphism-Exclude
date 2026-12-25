module

public import Isomorphism.First.Alternative.Labels.Rank

@[expose] public section

/-!
# Compiling the class count and the exact owner indices

Only the relation matrix is needed to compute the labels. Equality
of class names is tested by a table read, so the class names
themselves need no bit representation.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula

variable {α : Type} {Γ : Context α} {n : α → ℕ} {A : α → Type}
    {f : ∀ a, Fin (n a) → A a} {i j : ∀ a, Fin (n a)}

theorem later_check (hn : Num Γ n) (hr : Grid Γ (fun a u v => f a u = f a v))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Check Γ (fun a => later (f a) (f a (j a)) (i a)) := by
  have next := Num.finIndex Γ n
  have larger := Check.lt (hi.liftFin n) next
  have eq := (hr.liftFin n).read (hn.liftFin n)
    (i := Sigma.snd) (j := fun z => j z.1) next (hj.liftFin n)
  exact Check.existsFin hn (p := fun a k => i a < k ∧ f a k = f a (j a)) (larger.both eq)

theorem last_check (hn : Num Γ n) (hr : Grid Γ (fun a u v => f a u = f a v))
    (hi : Num Γ (fun a => (i a).val)) : Check Γ (fun a => last (f a) (i a)) :=
  (later_check hn hr hi hi).neg

variable [∀ a, DecidableEq (A a)]

theorem class_count (hn : Num Γ n) (hr : Grid Γ (fun a u v => f a u = f a v)) :
    Num Γ (fun a => ((List.finRange (n a)).map (f a)).dedup.length) := by
  have check := last_check (hn.liftFin n)
    (f := fun z : Σ a, Fin (n a) => f z.1) (i := Sigma.snd) (hr.liftFin n) (Num.finIndex Γ n)
  exact (Num.sumFin hn (f := fun a i => mark (last (f a) i)) check.num).congr fun _ => last_count _

theorem class_index (hn : Num Γ n) (hr : Grid Γ (fun a u v => f a u = f a v))
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((List.finRange (n a)).map (f a)).dedup.idxOf (f a (j a))) := by
  let g := fun z : Σ a, Fin (n a) => f z.1
  have l := last_check (hn.liftFin n) (f := g) (i := Sigma.snd) (hr.liftFin n) (Num.finIndex Γ n)
  have r := later_check (hn.liftFin n) (f := g) (i := Sigma.snd)
    (j := fun z => j z.1) (hr.liftFin n) (Num.finIndex Γ n) (hj.liftFin n)
  exact (Num.sumFin hn (f := fun a i => mark (last (f a) i ∧ later (f a) (f a (j a)) i))
    (l.both r).num).congr fun _ => last_index _ _

def numbered {n : ℕ} {Y : Type} [DecidableEq Y] (f : Fin n → Y) :=
  let l := ((List.finRange n).map f).dedup
  Codec.nat.put l.length ++ (Codec.nat.vector n).put (fun i => l.idxOf (f i))

theorem numbered_word (hn : Num Γ n) (hr : Grid Γ (fun a u v => f a u = f a v)) :
    Word Γ (fun a => numbered (f a)) := by
  have body := class_index (hn.liftFin n) (f := fun z : Σ a, Fin (n a) => f z.1)
    (j := Sigma.snd) (hr.liftFin n) (Num.finIndex Γ n)
  exact (class_count hn hr).put.append (Word.vector hn
    (f := fun a i => ((List.finRange (n a)).map (f a)).dedup.idxOf (f a i)) body)

end GI.RAM.FrameTable.Labels
