module

public import GIMachine.Graph.Empty
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# From positive measured instances to the public theorem

This step is independent of the graph solver. It implements order zero and
absorbs the additional control bit and the small-degree convention uniformly.
-/

namespace GI

def OnPositiveRows (p : RAM.Program) (C a b : Nat) : Prop :=
  ∀ (n : Nat) (G H : SimpleGraph (Fin n)) (r s : Rows n), 0 < n →
    Presents r G → Presents s H →
    ∃ ans, Correct G H ans ∧ RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
      (Budget C a b n (internalDegree r s))

theorem budget_add_constant (C k a b n d : Nat) :
    Budget C a b n d + k ≤ Budget (C + k) a b n d := by
  simp only [Budget, Nat.add_mul]
  apply Nat.add_le_add_left
  have h1 : 1 ≤ 2 ^ (a * d * loglogUp d) := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ (n + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  simpa using Nat.mul_le_mul (Nat.mul_le_mul_left k h1) h2

theorem uniform_of_positive_rows {p : RAM.Program} {C a b : Nat}
    (h : OnPositiveRows p C a b) : UniformGI := by
  let C' := C * 2 ^ (a * 5 * loglogUp 5)
  refine uniform_iff_rows.mpr ⟨RAM.withEmpty p, C' + 9, a, b, by omega, ?_⟩
  intro n d G H r s hG hH hr hs
  have hbase := budget_add_constant C' 9 a b n d
  cases n with
  | zero =>
    exact ⟨_, correct_empty G H, (RAM.empty_run p r s).mono
      ((Nat.le_add_left _ _).trans hbase)⟩
  | succ n =>
    have hn := Nat.succ_pos n
    have hd := (actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩
    obtain ⟨ans, correct, run⟩ := h _ G H r s hn hr hs
    exact ⟨ans, correct, (RAM.positive_run p r s hn run).mono
      ((Nat.add_le_add (budget_internal hd) (show 1 ≤ 9 by decide)).trans hbase)⟩

/-- Even a public solver can be analyzed using only the degree extracted
from its input. This equivalence adds no hidden degree oracle. -/
theorem uniform_iff_positive_rows :
    UniformGI ↔ ∃ (p : RAM.Program) (C a b : Nat), OnPositiveRows p C a b := by
  constructor
  · intro h
    obtain ⟨p, C, a, b, _, hp⟩ := uniform_iff_rows.mp h
    refine ⟨p, C, a, b, ?_⟩
    intro n G H r s _ hr hs
    have hdeg := (actualDegree_le_iff hr hs (internalDegree r s)).mp (le_max_right _ _)
    exact hp n _ G H r s hdeg.1 hdeg.2 hr hs
  · rintro ⟨_, _, _, _, h⟩
    exact uniform_of_positive_rows h

end GI
