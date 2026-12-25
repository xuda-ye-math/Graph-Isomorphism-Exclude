module

public import GIMachine.Window.Direct
public import GIReduce.Bound.SingleExponential.Window.Price

@[expose] public section

/-!
# A single bit program for every short faithful intersection

The internal entry preserves the caller's reserved registers. The external
entry charges the input word, the execution, and the compressed answer.
Both entries run the same closed string procedure for all degree bounds.
-/

namespace GI.RAM.SingleExponentialWindow

open GI.Faithful GI.SingleExponential GI.SingleExponential.Window

variable {a b d N : ℕ} (e : ℕ) (x : Faithful.Input d)

theorem direct_run (k : ℕ) (s : State) (h : s.reg 0 = x.payload.encode)
    (he : Window.scratch k s) :
    RunsTo (Window.directProgram k) s (s.set 0 (x.encodeReply (solve e x).1))
      (Window.directFactor k * (solve e x).2 ^ 120) :=
  Window.direct_run k e x s h he

theorem direct_scaled (hd : 5 ≤ d) (hn : x.degree ≤ (Scales.mk d).P ^ a) :
    RunsIn (Window.externalProgram 0) x.payload.encode (x.encodeReply (solve e x).1)
      ((Window.directFactor 0 + 15) * workScale d ^ (directExponent a e * 120)) := by
  rw [pow_mul]
  exact (Window.direct_external 0 e x).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (direct_priced e x hd hn) _))

theorem small_scaled (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hn : x.degree ≤ (Scales.mk d).P ^ a * (Nat.clog 2 N + 1)^b) :
    RunsIn (Window.externalProgram 0) x.payload.encode (x.encodeReply (solve e x).1)
      ((Window.directFactor 0 + 15) * (workScale d ^ (shortExponent a b e * 120) *
        N ^ (shortExponent a b e * 120))) := by
  rw [pow_mul, pow_mul N, ← mul_pow]
  exact (Window.direct_external 0 e x).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (small_priced e x hd hN hn) _))

theorem visible :
    ∃ (p : Program) (C : ℕ), 0 < C ∧ ∀ (a b d N : ℕ) (x : Faithful.Input d),
      5 ≤ d → 16 ≤ N → x.degree ≤ (Scales.mk d).P ^ a * (Nat.clog 2 N + 1)^b →
      ∃ r : Option (GeneratorCoset (Window.Table x.degree)),
        (GeneratorCoset.interpret r).solutions = x.payload.lifts ∧
        (∀ z, r = some z → z.generators.length ≤ x.degree^2) ∧
        RunsIn p x.payload.encode ((Payload.cosetCodec x.degree).option.put r)
          (C * (workScale d ^ (shortExponent a b 0 * 120) *
            N ^ (shortExponent a b 0 * 120))) := by
  refine ⟨Window.externalProgram 0, Window.directFactor 0 + 15,
    (by decide : 0 < 15).trans_le (Nat.le_add_left _ _), ?_⟩
  intro a b d N y hd hN hn
  have hg := solve_correct 0 y
  refine ⟨y.numberedReply (solve 0 y).1, y.visible_reply _ hg, ?_, small_scaled 0 y hd hN hn⟩
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [GeneratorCoset.project, List.length_map]
  exact hg.2 r hr

end GI.RAM.SingleExponentialWindow
