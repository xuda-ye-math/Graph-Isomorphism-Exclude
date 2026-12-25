module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Tick

@[expose] public section

/-!
# Bounded iteration of the chief refinement

The first k ticks have exactly the result of the original shrink
procedure when the initial upper order is at most 2^k. The actual
loop stores at most the square of the original degree in generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

open scoped IsMulCommutative GI.Vector.Affine.Frame.Chief.Elementary

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {B : M.NormalNode} (e : Elementary M B)

theorem shrink_eq (k : ℕ) (hc : Nat.card e.upper.group ≤ 2 ^ k) :
    (shrink k e hc).upper = (tick^[k] e).upper := by
  induction k generalizing e with
  | zero =>
    have : Nontrivial e.upper.group := e.upper.group.nontrivial_iff_ne_bot.mpr
      (bot_lt_iff_ne_bot.mp (bot_le.trans_lt e.strict))
    exact False.elim (Finite.one_lt_card.not_ge hc)
  | succ k ih =>
    rw [shrink]
    split
    · rename_i hs he
      have fix : tick e = e := by rw [tick,he]; rfl
      exact congrArg Elementary.upper (Function.iterate_fixed fix (k+1)).symm
    · rename_i C he
      rw [Function.iterate_succ_apply]
      have ht : tick e = (e.descend C).val := by rw [tick,he]; rfl
      rw [ht]
      exact ih _ _

end

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}
    {e : ∀ i, Elementary (M i) (B i)}

namespace Interval

variable (h : Interval (M := M) (B := B) Γ u e)
include h

theorem iterate :
    PermList Γ (fun i => (tick^[Fintype.card (P i) ^ 2] (e i)).upper.gens.map (u i)) := by
  let z := fun i k => tick^[k] (e i)
  let w := fun i k => (Codec.permutation (m i)).list.put ((z i k).upper.gens.map (u i))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun y => w y.1 y.2)
  have lower := h.toBase.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
  have prime : Num Δ (fun y => (z y.1 y.2).q) := by
    apply (h.prime.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)).congr
    intro y
    exact (tick_q (e y.1) y.2).symm
  have history : Interval (M := fun y => M y.1) (B := fun y => B y.1) Δ
      (fun y => u y.1) (fun y => z y.1 y.2) := ⟨lower,prime,Word.input Δ none⟩
  have step : Word Δ (fun y => w y.1 (y.2+1)) := by
    apply Word.congr history.tick_word
    intro y
    simp only [w,z,Function.iterate_succ_apply']
  have hk := (h.degree.mul h.degree).congr (fun i => (pow_two (m i)).symm)
  have small : ∀ i k, k ≤ (m i)^2 → (w i k).length ≤ Atom.Probe.space (m i) ((m i)^2) := by
    intro i k _
    apply Atom.Probe.list_size
    rw [List.length_map,← (h.numbered i).size]
    exact (z i k).upper.short
  apply Word.congr (Word.iterate (v := w) h.upper hk step (Atom.Probe.space_num h.degree hk) small)
  intro i
  exact congrArg (w i) (congrArg (fun n => n^2) (h.numbered i).size.symm)

theorem finish :
    PermList Γ (fun i => (shrink (Fintype.card (P i) ^ 2) (e i)
      ((e i).upper.group.card_le_card_group.trans (card_bound (M i)))).upper.gens.map (u i)) := by
  apply Word.congr h.iterate
  intro i
  dsimp only
  rw [shrink_eq]

end Interval
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

