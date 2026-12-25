module

public import Isomorphism.Enumeration.Intersections
public import Isomorphism.Enumeration.Controller
public import Isomorphism.Enumeration.Overhead
public import GITheory.Bound.Enumeration.Scale
public import GIReduce.Table.First.Calls
public import GIReduce.Table.Question
public import Isomorphism.First.Caller.Frame

@[expose] public section

/-!
# The graph packet and its faithful intersection calls

This table precedes the recursive faithful computation. Its total
work, number of calls and largest packet can each use the enumeration
scale. Substitution takes place just once at this interface. The
recursive solver has its own internal bounds for descending calls.
-/

namespace GI.Enumeration.Table

open GI.Bound GI.Faithful GI.Tables

variable {d s a b : ℕ} {G : Type} [Group G]
    (e : ℕ) (R : Numbered d s G) (q : Question d G)

def questionPrice (a b e : ℕ) : Monomial := Monomial.plus ⟨0, 5 + e⟩ ⟨a, 2 * b⟩

theorem question_fee {fee : ℕ}
    (price : fee ≤ EnumerationBudget 1 a b (q.problem.input (addAuxiliary R q.extra)).degree d) :
    q.problem.units (addAuxiliary R q.extra) * q.measure R ^ e + fee ≤
      (questionPrice a b e).eval (workScale d) (q.measure R) := by
  let B := addAuxiliary R q.extra
  have hN : 2 ≤ q.measure R := (by decide : 2 ≤ 16).trans (q.problem.min_measure B)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hN)
  apply Nat.add_le_add
  · change _ ≤ workScale d ^ 0 * q.measure R ^ (5 + e)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (q.problem.units_bound B)
  · rw [EnumerationBudget, Nat.one_mul, Nat.mul_comm a, Nat.pow_mul] at price
    apply le_trans price
    change _ ≤ workScale d ^ a * q.measure R ^ (2 * b)
    rw [Nat.pow_mul (q.measure R)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (q.problem.degree_le B) _)


def limits (p : Prices) (d N : ℕ) : Query.Limits :=
  ⟨p.work.eval (workScale d) N, p.calls.eval (workScale d) N,
    p.bits.eval (workScale d) N⟩

variable {r : Rates} {p : Prices} (T : Reduction r d)

def Metered (p : Prices) : Prop :=
  ∀ {G : Type} [Group G] {s : ℕ} (R : Numbered d s G) (t : Tables.Input G)
    (f : ∀ q : r.Request R t, q.val.Reply),
    Query.Within (fun q => q.val.measure R) f (T.expand R t) (limits p d (t.measure R))

/-- A structural routine may use rates depending on d if their evaluated
limits have a single uniform majorant. -/
theorem metered_of_rates (priced : T.Priced)
    (bound : ∀ N, 16 ≤ N →
      let l := r.limits (Scales.mk d) N
      l.work ≤ p.work.eval (workScale d) N ∧
      l.calls ≤ p.calls.eval (workScale d) N ∧
      l.bits ≤ p.bits.eval (workScale d) N) :
    Metered T p := by
  intro G _ s R t f
  have h := priced R t f
  obtain ⟨hw, hc, hb⟩ := bound _ (t.min_measure R)
  exact ⟨h.1.trans hw,
    h.2.1.trans hc, fun q hq => (h.2.2 q hq).trans hb⟩

def tablePrice (p : Prices) (a b e : ℕ) : Monomial :=
  p.work.plus (p.calls.product ((questionPrice a b e).substitute p.bits))

variable (w : Graph.Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (g : ∀ x : Faithful.Input d, x.Reply) (fee : Faithful.Input d → ℕ)

/-- The answer order may vary. Each listed element still lies in the original subgroup. -/
theorem first_correct (ht : T.Correct) (hg : ∀ x : Faithful.Input d, x.Good (g x))
    {xs : w.Items} (perm : xs.Perm (w.ambient ((w.firstPlan h hf T).run g))) :
    listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p ∧ ∀ y ∈ xs, y ∈ listGroup w.body.1 := by
  obtain ⟨he, hl⟩ := w.firstTrace_correct h hf T ht (w.firstPlan_trace h hf T g hg perm)
  refine ⟨he, hl, ?_⟩
  intro y hy
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hy)
  exact z.property

theorem first_question_fee (price : ∀ x, fee x ≤ EnumerationBudget 1 a b x.degree d)
    (q : w.FirstTask h hf r) :
    (w.firstResolve h hf r q).totalCost g fee ≤
      (questionPrice a b r.operation).eval (workScale d) (q.val.measure (w.firstBase h hf)) := by
  simp only [Graph.Payload.firstResolve, WreathRequest.plan, Query.totalCost,
    Query.localCost, Query.requests, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  exact question_fee r.operation (w.firstBase h hf) q.val (price _)

theorem first_price (ht : Metered T p)
    (price : ∀ x, fee x ≤ EnumerationBudget 1 a b x.degree d) :
    (w.firstPlan h hf T).totalCost g fee ≤ (tablePrice p a b r.operation).eval (workScale d)
      ((w.firstTable h hf).measure (w.firstBase h hf)) := by
  rw [Graph.Payload.firstPlan, Query.totalCost_substitute]
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  have hN : 2 ≤ t.measure R := le_trans (by decide) (t.min_measure R)
  unfold tablePrice
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hN)
  rw [Monomial.product_eval, Monomial.substitute_eval]
  exact Query.Within.totalCost (ht R t _) _ _ fun q hq =>
    (first_question_fee w h hf g fee price q).trans ((questionPrice a b r.operation).mono_size _ hq)

theorem first_budget (ht : Metered T p)
    (price : ∀ x, fee x ≤ EnumerationBudget 1 a b x.degree d) :
    let m := tablePrice p a b r.operation
    (w.firstPlan h hf T).totalCost g fee ≤
      EnumerationBudget 1 m.param (4 * 14 * m.size) w.encode.length d := by
  intro m
  apply le_trans (first_price T w h hf g fee ht price)
  rw [EnumerationBudget, Nat.one_mul, Nat.mul_comm m.param, Nat.pow_mul,
    Nat.pow_mul (w.encode.length + 2), Nat.pow_mul (w.encode.length + 2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((w.first_size h hf).trans (Nat.pow_le_pow_left w.raw_size _)) _)

end GI.Enumeration.Table

/-!
# Linking a table caller with one intersection program

The concrete call log pays for all repetitions. The unit-coefficient
budget is used inside the dialogue and the intersection multiplier is
charged at the outer link. The final register permutation is free.
-/

namespace GI.Enumeration.Table

open GI.RAM GI.Graph.FirstPlans GI.Tables GI.Bound

variable {k : ℕ}

theorem Intersections.polynomial (I : Intersections k) (d : ℕ) (hd : 5 ≤ d) :
    ∃ g : Graph.FirstPlans.Answers d, Valid g ∧
      Block.Implements I.program (port (Alternative.Direct.inner k) g)
        (fee (fun x : Faithful.Input d => x.degree)
          (fun x => EnumerationBudget 1 I.a I.b x.degree d) d I.C 1) := by
  obtain ⟨g, hg, h⟩ := I.execute d hd
  refine ⟨g, hg, ?_⟩
  intro x s t hst
  obtain ⟨n, run, price⟩ := h x s t hst
  refine ⟨n, run, price.trans ?_⟩
  simp only [fee, Nat.pow_one, EnumerationBudget, Nat.one_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

def payload {ctx : Graph.Interface} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}
    (p : Prices) (correct : ∀ d hd, (T d hd).Correct) (priced : ∀ d hd, Metered (T d hd) p)
    (L : Caller ctx (Alternative.Direct.inner k) T) (I : Intersections k) :
    PayloadImplementation ctx :=
  let m := tablePrice p I.a I.b r.operation
  let j := max L.k 2
  { program := L.code.link I.program
    C := (L.A + I.C) * 3 ^ j
    a := (m.param + 1) * j
    b := (4 * 14 * m.size + 1) * j
    execute := by
      intro d hd w h hf
      obtain ⟨g, hg, impl⟩ := I.polynomial d hd
      obtain ⟨xs, perm, run⟩ := L.run d hd w h hf g hg
      obtain ⟨he, hl, _⟩ := first_correct (T d hd) w h hf g (correct d hd) hg perm
      refine ⟨xs, he, hl, ?_⟩
      intro s hs hw
      obtain ⟨n, eval, bnd⟩ := run s hs hw
      obtain ⟨u, exec, cost⟩ := eval.realize impl
      have full := first_budget (T d hd) w h hf g
        (fun x => EnumerationBudget 1 I.a I.b x.degree d) (priced d hd)
        (a := I.a) (b := I.b) (fun _ => le_rfl)
      refine ⟨u, exec, cost.trans ?_⟩
      apply le_trans _ (EnumerationBudget.overhead (L.A + I.C) j full)
      exact linked_cost _ _ _ _ _ _ _ _ _ _ _ (w.firstPlan_degree h hf (T d hd) g) bnd }

def rooted (I : PayloadImplementation (Frame.outer 40)) :
    PayloadImplementation (Graph.Rooted.channel 40 le_rfl) where
  program := I.program.rename (Frame.names 40)
  C := I.C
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

end GI.Enumeration.Table
