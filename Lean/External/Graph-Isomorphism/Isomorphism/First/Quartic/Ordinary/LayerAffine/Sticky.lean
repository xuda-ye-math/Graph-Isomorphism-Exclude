module

public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Iteration stopped by the first unanswered query

Completed states have a common length bound. The pending request
might be longer. Keep the index and word of the last completed
state, then repeat its transition once to return the full request.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Sticky

open GI.RAM GI.RAM.Formula

def last (v : ℕ → Bits) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let i := last v n
    if (v (i+1)).headD false then i else i+1

variable (v : ℕ → Bits)

theorem le (n : ℕ) : last v n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [last]
    split <;> omega

theorem completed (h : (v 0).headD false = false) (n : ℕ) :
    (v (last v n)).headD false = false := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [last]
    cases he : (v (last v n + 1)).headD false
    · exact he
    · exact ih

theorem moving (n : ℕ) (h : (v (last v n+1)).headD false = false) :
    last v n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last] at h ⊢
    by_cases he : (v (last v n + 1)).headD false = true
    · rw [ite_eq_left he,he] at h
      contradiction
    · rw [ite_eq_right he]
      exact congrArg Nat.succ (ih (Bool.eq_false_iff.mpr he))

theorem next (n : ℕ) (hold : ∀ i ≤ n, (v i).headD false = true → v (i+1) = v i) :
    v (last v n + 1) = v (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i hi => hold i (hi.trans (Nat.le_succ n)))
    simp only [last]
    cases he : (v (last v n + 1)).headD false with
    | true =>
      rw [ite_eq_left rfl,e,hold _ le_rfl (e ▸ he)]
    | false =>
      rw [ite_eq_right Bool.false_ne_true,moving _ n he]

def record (n : ℕ) := Codec.nat.put (last v n) ++ v (last v n)

variable {α : Type} {Γ : Context α} {N B : α → ℕ} {w : α → ℕ → Bits}

def Step (Γ : Context α) (N : α → ℕ) (w : α → ℕ → Bits) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ i : β → ℕ, Num Δ i → (∀ a, i a ≤ N (e a)) →
    (∀ a, (w (e a) (i a)).headD false = false) →
    Word Δ (fun a => w (e a) (i a)) → Word Δ (fun a => w (e a) (i a+1))

theorem advance (h : Step Γ N w) (init : ∀ a, (w a 0).headD false = false)
    {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (k : β → ℕ) (hk : ∀ a, k a ≤ N (e a))
    (old : Word Δ (fun a => record (w (e a)) (k a))) :
    Num Δ (fun a => last (w (e a)) (k a)) ∧
    Word Δ (fun a => w (e a) (last (w (e a)) (k a)+1)) := by
  have idx : Num Δ (fun a => last (w (e a)) (k a)) :=
    old.headField.congr fun _ => field_zero _ _
  have cur : Word Δ (fun a => w (e a) (last (w (e a)) (k a))) :=
    (old.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _
  exact ⟨idx,h inc _ idx (fun a => (le _ _).trans (hk a))
    (fun a => completed _ (init _) _) cur⟩

theorem iterate (start : Word Γ (fun a => w a 0)) (hn : Num Γ N)
    (h : Step Γ N w) (init : ∀ a, (w a 0).headD false = false)
    (hold : ∀ a i, i ≤ N a → (w a i).headD false = true → w a (i+1) = w a i)
    (hb : Num Γ B)
    (size : ∀ a i, i ≤ N a → (w a i).headD false = false → (w a i).length ≤ B a) :
    Word Γ (fun a => w a (N a+1)) := by
  let y := fun a m => record (w a) m
  let Δ := (Γ.bindFin N).adjoin fun z => y z.1 z.2.val
  have old : Word Δ (fun z => y z.1 z.2.val) := Word.input Δ none
  have inc : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
  obtain ⟨index,out⟩ := advance h init inc (fun z => z.2.val) (fun z => z.2.isLt.le) old
  have tick : Word Δ (fun z => y z.1 (z.2.val+1)) := by
    apply (out.iteTop old (((index.add (Num.const _ 1)).put).append out)).congr
    intro z
    simp only [y,record,last]
    split <;> rfl
  have zero : Word Γ (fun a => y a 0) := (Word.const Γ (Codec.nat.put 0)).append start
  have loop := Word.iterateFin (v := y) zero hn tick ((hn.add (Num.const _ 1)).add hb) (by
    intro a i hi
    dsimp only [y]
    rw [record,List.length_append,Codec.nat_length]
    have il := (le (w a) i).trans hi
    exact Nat.add_le_add (Nat.add_le_add_right il 1) (size a _ il (completed _ (init a) _)))
  have final := (advance h init (β := α) (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    N (fun _ => le_rfl) loop).2
  exact final.congr fun a => next _ _ (hold a)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Sticky
