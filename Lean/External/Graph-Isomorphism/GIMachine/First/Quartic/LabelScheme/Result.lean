module

public import GIMachine.First.Quartic.LabelScheme.Initial
public import GIMachine.First.Quartic.LabelScheme.Native
public import GIMachine.First.Quartic.LabelScheme.Ready

@[expose] public section

/-!
# Uniform compilation of the full listed label plan

One program reads the supplied upper bound, the aligned actions and
the two generator lists. It writes the profile of the semantic plan
with no group oracle or calls to any label solver. Every terminal of
that plan uses the same original layer by `native`.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open First.Labels

theorem transform : Transform Source.input Source.output := by
  intro α Γ e h
  have v := Source.visible h
  have answer := Tree.compute Job.valid Job.ready (fun i => (e i).initial)
    (v.key false) v.active.card (Source.weight v) (Source.room v)
  exact answer.congr (fun i => (e i).initial_eq)

theorem Source.output_length (v : Source) :
    v.output.length ≤ 2 * (v.n ^ 2 * v.m ^ 2) * v.basis.room := by
  have h : v.output.length + v.basis.room ≤ 2 * v.initial.weight * v.basis.room :=
    Job.valid.out v.initial le_rfl
  have hn : v.part.A.card ≤ v.n :=
    (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  have hw : v.initial.weight ≤ v.n ^ 2 * v.m ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left v.part.clusterCount _)
  exact ((Nat.le_add_right _ _).trans h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (v : Source) (s : State), high k s →
      RunsTo (P k) (s.set 0 v.input) (s.set 0 v.output) (A * (v.input.length + 1) ^ b) :=
  transform.program

end GI.RAM.First.Quartic.LabelScheme
