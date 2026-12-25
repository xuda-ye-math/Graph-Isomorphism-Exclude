module

public import GIMachine.Quartic.Affine.Nonprincipal.Run
public import GIMachine.Quartic.Affine.Nonprincipal.Tests

@[expose] public section

/-!
# RAM search for the first visible section

The scanning loop stores the current denominator by its compressed
generators in the original numbering. The head is recomputed from
that state when the loop finishes.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Faithful GI.Vector.Affine

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a)) (ev : Evaluates)
    (hi : ∀ a, (M a).action.Simple) (hn : ∀ a, ¬ Principal (M a).action (x a).f)

include h v

theorem nextHead_word (B : ∀ a, Quiet (x a))
    (hb : PermList Γ (fun a => (B a).val.gens.map (u a))) :
    PermList Γ (fun a => (nextHead (x a) (hn a) (B a)).upper.gens.map (u a)) ∧
    Scan.Table Γ (fun a => u a (nextHead (x a) (hn a) (B a)).seed) := by
  let w := fun a => searchView (v a)
  have hg : PermList Γ (fun a => (M a).gens.map (w a).act) := by
    apply Word.congr h.perms
    intro a
    simp only [w,search_act]
  have ht : Given Γ w (fun a => (B a).val) := by
    apply Word.congr hb
    intro a
    simp only [w,search_act]
  have hw := oneStep w (fun a => (M a).gens) (fun a => (M a).generated)
    (fun a => (B a).val) (fun a => (x a).proper _ (hn a) (B a).property)
    h.degree hg ht
  constructor
  · apply Word.congr hw.1
    intro a
    simp only [w,search_act]
    rfl
  apply Word.congr hw.2
  intro a
  simp only [w,search_act]
  rfl

include ev

theorem advance_word (B : ∀ a, Quiet (x a))
    (hb : PermList Γ (fun a => (B a).val.gens.map (u a))) :
    PermList Γ (fun a => (advance (x a) (hi a) (hn a) (B a)).val.gens.map (u a)) := by
  have hu := (nextHead_word h v hn B hb).1
  have ht := (tests h v ev (fun a => (nextHead (x a) (hn a) (B a)).upper) hu).1
  apply Word.congr (Word.iteEq ht (Num.const Γ 1) hu hb)
  intro a
  by_cases he : (x a).visible (nextHead (x a) (hn a) (B a)).upper = none
  · simp only [advance, dite_eq_left he, ite_eq_left (bit_true he)]
  simp only [advance, dite_eq_right he, bit_false he, zero_ne_one, ↓reduceIte]

set_option maxHeartbeats 600000 in
theorem last_word :
    PermList Γ (fun a => (last (x a) (hi a) (hn a)).val.gens.map (u a)) := by
  let q := fun a i => (advance (x a) (hi a) (hn a))^[i] (start (x a))
  let w := fun a i => (Codec.permutation (m a)).list.put ((q a i).val.gens.map (u a))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hd : Data Δ (M := fun z => M z.1) (fun z => u z.1) (fun z => x z.1) :=
    h.pull Prod.fst some (fun _ _ => rfl)
  have old : PermList Δ (fun z => (q z.1 z.2).val.gens.map (u z.1)) := Word.input Δ none
  have step : Word Δ (fun z => w z.1 (z.2+1)) := by
    apply Word.congr (advance_word (Γ := Δ) (M := fun z => M z.1) hd (fun z => v z.1)
      ev (fun z => hi z.1) (fun z => hn z.1) (fun z => q z.1 z.2) old)
    intro z
    simp only [w, q, Function.iterate_succ_apply']
  have hk := (h.degree.mul h.degree).congr (fun a => (pow_two (m a)).symm)
  have hsize : ∀ a i, i ≤ (m a)^2 → (w a i).length ≤ Atom.Probe.space (m a) ((m a)^2) := by
    intro a i _
    apply Atom.Probe.list_size
    rw [List.length_map, ← (v a).size]
    exact (q a i).val.short
  have hw : Word Γ (fun a => w a 0) := PermList.empty m
  apply Word.congr (Word.iterate (v := w) hw hk step (Atom.Probe.space_num h.degree hk) hsize)
  intro a
  exact congrArg (w a) (congrArg (fun n => n^2) (v a).size.symm)

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
