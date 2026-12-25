module

public import Isomorphism.Quartic.Model.Graph
public import Isomorphism.Quartic.Budget

@[expose] public section

/-!
# A single execution for every admissible degree bound

The input contains only the two ordered graph presentations. Choose
the answer, final state and exact step count before the public degree
bound. Both prices cover the whole input and output as well as the
machine steps. The polynomial bound applies to the same run.
-/

namespace GI.Quartic.Model

theorem HasWindow.execution {p : RAM.Program} (h : HasWindow p) :
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n), Presents r G → Presents s H →
      ∃ ans steps out, Correct G H ans ∧
        RAM.Halts ⟨[p], RAM.State.initial (encodeInput r s)⟩ steps out ∧
        out.reg 1 = (Codec.answer n).put ans ∧
        ∀ d, DegreeBound G d → DegreeBound H d →
          let cost := (encodeInput r s).length + steps + (out.reg 1).length
          cost ≤ C * 2 ^ (a * d ^ 4) * (n + 2) ^ b ∧
          ∀ K : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
            cost ≤ C * (n + 2) ^ (2 * (a * K) + b) := by
  obtain ⟨C, a, b, hC, full, _⟩ := h
  refine ⟨C, a, b, hC, ?_⟩
  intro n G H r s hr hs
  obtain ⟨ans, good, steps, out, run, result, cost⟩ :=
    (iff_actual_rows p C a b).mp full n G H r s hr hs
  refine ⟨ans, steps, out, good, run, result, ?_⟩
  intro d hG hH
  have hd := (actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩
  have fee := cost.trans (budget_mono le_rfl hd)
  rw [result]
  exact ⟨fee, fun K hK => fee.trans (budget_window C a b hK)⟩

end GI.Quartic.Model
