module

public import GIMachine.Window.Program
public import GIReduce.Bound.Window.Scale
public import GIReduce.Bound.Window.Restore

@[expose] public section

/-!
# Cost and correctness at the direct intersection window

The cost in this theorem starts at the serialized string instance and
ends at the serialized output. The semantics of the recovered coset
are included, while the two format conversions have separate costs.
-/

noncomputable section

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window GI.Faithful.Window.Closed GI.RAM.Stacks
open GraphIso.Cost

/-- The output can be interpreted without access to the trace. -/
theorem output_spec (q : Task) :
    ∃ y : outputType.denote, finish q = Compiler.wire outputType y ∧
      q.Valid (Bridge.decode q y) ∧ Bridge.Proper q y ∧ Bridge.Short q y :=
  ⟨output q,rfl,correct q,proper q⟩

theorem scale_cost {d k : ℕ} (x : Input d) (hd : 5 ≤ d) (hs : x.degree ≤ ceiling d k)
    (c : ℕ) :
    (2 * (task x).bound c)^120 ≤ (Scales.mk d).W^((externalExponent k c+1)*120) := by
  have hw : 2 ≤ (Scales.mk d).W := Nat.le_self_pow (show d ≠ 0 by omega) _
  rw [pow_mul,pow_succ (Scales.mk d).W (externalExponent k c),Nat.mul_comm 2]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (bound_power x hs hd c) hw) _

theorem window :
    ∃ c, ∀ (d k : ℕ) (x : Input d), 5 ≤ d → x.degree ≤ ceiling d k →
      RunsIn program (start (task x)) (finish (task x))
        (price * (Scales.mk d).W^((externalExponent k c+1)*120)) ∧
      ∃ y : outputType.denote, finish (task x) = Compiler.wire outputType y ∧
        x.Good (restore x (Bridge.decode (task x) y)) := by
  obtain ⟨c,hp⟩ := Bridge.priced
  refine ⟨c,fun d k x hd hs => ?_⟩
  obtain ⟨y,he,hv,_⟩ := output_spec (task x)
  exact ⟨(execution (task x) c hp).mono (Nat.mul_le_mul_left _ (scale_cost x hd hs c)),
    y,he,restore_good x _ hv⟩

theorem frame (P : Ports) :
    ∃ c, ∀ (d k : ℕ) (x : Input d), 5 ≤ d → x.degree ≤ ceiling d k →
      ∀ s, P.ready s →
        RunsTo (routine P) (s.set P.input (start (task x))) (s.set P.output (finish (task x)))
          (factor P * (Scales.mk d).W^((externalExponent k c+1)*120)) := by
  obtain ⟨c,hp⟩ := Bridge.priced
  exact ⟨c,fun d k x hd hs _ h =>
    (invoke (task x) c hp P h).mono (Nat.mul_le_mul_left _ (scale_cost x hd hs c))⟩

end GI.RAM.Window
