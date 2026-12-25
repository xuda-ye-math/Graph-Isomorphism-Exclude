module

public import Isomorphism.LogSquared.GraphRAM.Port
public import Isomorphism.SingleExponential.Tables.Caller

@[expose] public section

/-! # A squared-logarithmic graph payload program from faithful answers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.GraphRAM

open GI.Graph GI.RAM

structure PayloadImplementation (ctx : Interface) where
  program : Program
  a : ℕ
  b : ℕ
  execute : ∀ d, 5 ≤ d → ∀ w : Payload, GammaHat d (listGroup w.body.1) → w.FaithfulFirst →
    ∃ xs : w.Items, listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
        RunsTo program s (s.set ctx.slot (w.output xs)) (LogSquaredBudget a b w.encode.length d)

namespace PayloadImplementation

variable {ctx : Interface} (I : PayloadImplementation ctx)

theorem realizes {d : ℕ} (hd : 5 ≤ d) (q : Request d) :
    ∃ r : Reply q, r.elems.length ≤ Nat.card q.P * Nat.card q.P ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = q.payload.encode →
        RunsTo I.program s (s.set ctx.slot (replyBits q r))
          (LogSquaredBudget I.a I.b q.payload.encode.length d) := by
  obtain ⟨xs, exactAnswer, short, run⟩ :=
    I.execute d hd q.payload q.payload_class q.first_injective
  obtain ⟨r, rfl⟩ := q.reply_exists xs exactAnswer
  rw [Request.numberedReply, List.length_map] at short
  exact ⟨r, short, run⟩

/-- The solver indexes the replies of the finite program. It receives the
degree already computed by the controller. -/
theorem implements {d : ℕ} (hd : 5 ≤ d) :
    ∃ f : StringSolver d, Compressed f ∧ Block.Implements I.program (ctx.port f)
      (fun q => LogSquaredBudget I.a I.b q.payload.encode.length d) := by
  refine ⟨fun q => (I.realizes hd q).choose, fun q => (I.realizes hd q).choose_spec.1, ?_⟩
  rintro q s _ ⟨hs, hw, rfl⟩
  exact (I.realizes hd q).choose_spec.2 s hs hw

end PayloadImplementation


open GI.Graph.FirstPlans GI.Tables GI.Bound GI.LogSquared.Wide.Wire
open GI.Enumeration.Table (tablePrice first_correct)

theorem overhead {n d q a b : ℕ} (A j : ℕ) (hq : q ≤ LogSquaredBudget a b n d) :
    A * (n + 2 + d + q) ^ j ≤ LogSquaredBudget ((1+a)*j) (A+(2+b+1)*j) n d := by
  have hn : n+2 ≤ LogSquaredBudget 0 1 n d := by simp [LogSquaredBudget]
  have hd : d ≤ LogSquaredBudget 1 0 n d := by
    rw [LogSquaredBudget.scale, pow_zero, mul_one, pow_one]
    exact (Nat.le_add_right d 2).trans (Scales.mk d).degree_le_P
  have h := LogSquaredBudget.sum (LogSquaredBudget.sum hn hd) hq
  simpa only [Nat.zero_add] using LogSquaredBudget.product
    (LogSquaredBudget.constant A n d) (LogSquaredBudget.power h j)

variable {f : Responses}

/-- Every occurrence in the ordered trace is charged separately. The reply
lists generate the paired subgroup, including when the second action has a kernel. -/
def payload {ctx : Graph.Interface} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}
    (correct : ∀ d hd, (T d hd).Correct) (priced : ∀ d hd, (T d hd).Priced)
    (L : Caller ctx (Alternative.Direct.inner 42) T) (I : FaithfulPort f 41)
    (hf : ∀ d hd, Valid (f d hd)) : PayloadImplementation ctx :=
  let m := tablePrice r.localPrice I.a I.b r.operation
  let j := max L.k 2
  { program := L.code.link (.seq (copy 26 0 1) I.code)
    a := (1 + m.param) * j
    b := L.A + 13 + (2 + 4 * 14 * m.size + 1) * j
    execute := by
      intro d hd w h hw
      have hg := hf d hd
      obtain ⟨xs, perm, run⟩ := L.run d hd w h hw _ hg
      obtain ⟨he, hl, _⟩ := first_correct (T d hd) w h hw _ (correct d hd) hg perm
      refine ⟨xs, he, hl, ?_⟩
      intro s hs input
      obtain ⟨n, eval, bnd⟩ := run s hs input
      obtain ⟨u, exec, cost⟩ := eval.realize (faithful I hd)
      have full := first_budget (T d hd) w h hw (f d hd) (priced d hd) (a := I.a) (b := I.b)
      refine ⟨u, exec, cost.trans ?_⟩
      apply le_trans _ (overhead (L.A + 13) j full)
      exact linked_cost _ _ _ _ _ _ _ _ _ _ _ (w.firstPlan_degree h hw (T d hd) (f d hd)) bnd }

def rooted (I : PayloadImplementation (Frame.outer 40)) :
    PayloadImplementation (Graph.Rooted.channel 40 le_rfl) where
  program := I.program.rename (Frame.names 40)
  a := I.a
  b := I.b
  execute := by
    intro d hd w h hf
    obtain ⟨xs, hg, hl, run⟩ := I.execute d hd w h hf
    refine ⟨xs, hg, hl, ?_⟩
    intro s hs hw
    have h₀ : (s.rename (Frame.names 40).symm).reg (Frame.outer 40).slot = w.encode := by
      change s.reg (Frame.names 40 0) = _
      rw [Frame.slot_name le_rfl]
      exact hw
    have hr := (run _ (Frame.ready le_rfl hs) h₀).rename (Frame.names 40)
    rw [State.rename_set, show (Frame.outer 40).slot = 0 from rfl, Frame.slot_name le_rfl,
      show (s.rename (Frame.names 40).symm).rename (Frame.names 40) = s from
        State.rename_symm (Frame.names 40).symm s] at hr
    exact hr


open GI.SingleExponential.Table in
def install (main : GI.CFSG.Factors) (I : FaithfulPort f 41)
    (hf : ∀ d hd, Valid (f d hd)) : PayloadImplementation (Graph.Rooted.channel 40 le_rfl) :=
  rooted (payload (reduction_correct main) (reduction_priced main) (caller le_rfl main) I hf)

end GI.LogSquared.GraphRAM
