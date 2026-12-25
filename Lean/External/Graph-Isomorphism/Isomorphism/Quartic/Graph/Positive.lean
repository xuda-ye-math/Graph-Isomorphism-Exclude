module

public import Isomorphism.Quartic.Budget
public import GIMachine.Graph.Empty

@[expose] public section

/-!
# From measured positive orders to the uniform quartic statement

The first bit selects the verified order-zero code. A positive order
continues on the unchanged input, with one extra unit of work.
-/

namespace GI.Quartic

def OnPositiveRows (p : RAM.Program) (C a b : ℕ) : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n), 0 < n →
    Presents r G → Presents s H →
    ∃ ans, Correct G H ans ∧ RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
      (QuarticBudget C a b n (internalDegree r s))

theorem withEmpty_bound {p : RAM.Program} {C a b : ℕ} (run : OnPositiveRows p C a b) :
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers (RAM.withEmpty p) G H input (QuarticBudget (C * 2 ^ (a * 5 ^ 4) + 9) a b n d) := by
  apply (quartic_iff_rows _ _ _ _).mpr
  intro n d G H r s hG hH hr hs
  have pad := budget_add_constant (C * 2 ^ (a * 5 ^ 4)) 9 a b n d
  cases n with
  | zero =>
    exact ⟨_, correct_empty G H, (RAM.empty_run p r s).mono
      ((Nat.le_add_left _ _).trans pad)⟩
  | succ n =>
    have hn := Nat.succ_pos n
    have hd := (actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩
    obtain ⟨ans, correct, halts⟩ := run _ G H r s hn hr hs
    exact ⟨ans, correct, (RAM.positive_run p r s hn halts).mono
      ((Nat.add_le_add (budget_internal hd) (show 1 ≤ 9 by decide)).trans pad)⟩

theorem uniform_of_positive_rows {p : RAM.Program} {C a b : ℕ}
    (run : OnPositiveRows p C a b) : UniformQuarticGI :=
  ⟨RAM.withEmpty p, C * 2 ^ (a * 5 ^ 4) + 9, a, b, Nat.succ_pos _, withEmpty_bound run⟩

theorem uniform_iff_positive_rows :
    UniformQuarticGI ↔ ∃ (p : RAM.Program) (C a b : ℕ), OnPositiveRows p C a b := by
  constructor
  · intro h
    obtain ⟨p, C, a, b, _, run⟩ := uniform_quartic_iff_rows.mp h
    refine ⟨p, C, a, b, ?_⟩
    intro n G H r s _ hr hs
    have hd := (actualDegree_le_iff hr hs (internalDegree r s)).mp (le_max_right _ _)
    exact run n _ G H r s hd.1 hd.2 hr hs
  · rintro ⟨_, _, _, _, run⟩
    exact uniform_of_positive_rows run

end GI.Quartic
