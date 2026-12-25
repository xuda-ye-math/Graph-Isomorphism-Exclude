module

public import GIMachine.Quartic.Aligned.Common.Schedule.Iteration.Tick
public import GIMachine.Quartic.Aligned.Common.Schedule.Iteration.Size
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Executing the full filtration from a single-column procedure

The iteration counter uses the unconditional permutation height bound.
No count, membership test or stopping criterion needs to be supplied
to the machine in addition to the one-column operation.
-/

namespace GI.RAM.Quartic.Aligned.Common.Schedule.Iteration

open Formula First First.Image GI.Height

variable {α : Type} {Γ : Context α}

theorem num_power {n : α → ℕ} (hn : Num Γ n) (k : ℕ) : Num Γ (fun a => (n a)^k) := by
  induction k with
  | zero => exact (Num.const _ 1).congr fun _ => (pow_zero _).symm
  | succ k ih => exact (ih.mul hn).congr fun _ => (pow_succ _ _).symm

private theorem next_word (adv : Advances) (x : α → Task) (hn : Num Γ (fun a => (x a).v.n))
    (hk : PermList Γ (fun a => (x a).k.map (x a).v.act)) :
    Word ((Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => (x z.1).state z.2))
      (fun z => (x z.1).state (z.2+1)) := by
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => (x z.1).state z.2)
  let e : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  exact tick (Γ := Δ) (fun z => x z.1) adv Prod.snd (hn.weaken e)
    (Word.weaken hk e) (Word.input Δ none)

private theorem iterate_to (adv : Advances) (x : α → Task) (hn : Num Γ (fun a => (x a).v.n))
    (hr : PermList Γ (fun a => (x a).s.map (x a).v.act))
    (hk : PermList Γ (fun a => (x a).k.map (x a).v.act))
    (n : α → ℕ) (h : Num Γ n) : Word Γ (fun a => (x a).state (n a)) :=
  Word.iterate (v := fun a => (x a).state) (start_word x hn hr) h
    (next_word adv x hn hk) (num_power (hn.add (Num.const _ 2)) 36)
    (fun a i _ => (x a).state_bound i)

theorem execute (adv : Advances) (x : α → Task) (hn : Num Γ (fun a => (x a).v.n))
    (hr : PermList Γ (fun a => (x a).s.map (x a).v.act))
    (hk : PermList Γ (fun a => (x a).k.map (x a).v.act)) :
    Word Γ (fun a => (x a).record (x a).R.track) := by
  have count : Num Γ (fun a => (x a).fuel) := (Num.const _ (256 * multiplier)).mul hn
  exact (iterate_to adv x hn hr hk _ count).congr (fun a => (x a).last)

theorem filtration (adv : Advances) (x : α → Task) (hn : Num Γ (fun a => (x a).v.n))
    (hr : PermList Γ (fun a => (x a).s.map (x a).v.act))
    (hk : PermList Γ (fun a => (x a).k.map (x a).v.act)) :
    Num Γ (fun a => (x a).R.levels) ∧ Word Γ (fun a => (x a).columns (x a).R.track) :=
  decode_record x (fun a => (x a).R.levels) (fun a => (x a).R.track) (execute adv x hn hr hk)

end GI.RAM.Quartic.Aligned.Common.Schedule.Iteration
