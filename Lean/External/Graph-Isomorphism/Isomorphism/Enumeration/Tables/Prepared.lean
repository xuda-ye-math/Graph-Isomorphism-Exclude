module

public import Isomorphism.Quartic.Graph.Reprice
public import Isomorphism.Enumeration.Caller
public import Isomorphism.Enumeration.Tables.Price
public import Isomorphism.Enumeration.Radical.Header
public import Isomorphism.First.Caller.Primitive.Size
public import Isomorphism.First.Caller.Adjusted.Frame

@[expose] public section

/-!
# One uniform interface to the listed primitive service

The actual search and chart exponents still use the internal degree d.
Only the price annotations in the type of the caller are made uniform.
The reduction has the same dialogue as the degree-indexed calculation.
-/

namespace GI.Enumeration.Table

variable (main : GI.CFSG.Factors)

open GI.Bound GI.Tables GI.Tables.Fixed.Enumeration
open GI.Quartic.Table (reprice reprice_program)

theorem reprice_metered {r : Rates} {d k : ℕ} {p : Prices}
    (M : PrimitiveService r d k) (u : Prices) (hd : 1 ≤ d)
    (hm : Metered (M.reduction hd) p) :
    Metered ((reprice M u).reduction hd) p := by
  intro G _ s R t f
  change Query.Within _ f ((reprice M u).program hd R t) _
  rw [reprice_program]
  exact hm R t f

def callerRates (r : Rates) : Rates :=
  { Fixed.Power.rates r 13 with localPrice := prices r }

def primitive (r : Rates) (d : ℕ) (hd : 5 ≤ d) : PrimitiveService (callerRates r) d 10 :=
  reprice (service main r hd) (prices r)

theorem primitive_correct (r : Rates) (d : ℕ) (hd : 5 ≤ d) : (primitive main r d hd).Correct :=
  service_correct main r hd

def reduction (r : Rates) (d : ℕ) (hd : 5 ≤ d) :
    Reduction (PrimitiveCost.rates (callerRates r) 10) d :=
  (primitive main r d hd).reduction ((by decide : 1 ≤ 5).trans hd)

theorem reduction_correct (r : Rates) (d : ℕ) (hd : 5 ≤ d) :
    (reduction main r d hd).Correct :=
  (primitive main r d hd).reduction_correct _ (primitive_correct main r d hd)

theorem reduction_metered (r : Rates) (d : ℕ) (hd : 5 ≤ d) :
    Metered (reduction main r d hd) (prices r) :=
  reprice_metered (service main r hd) (prices r) ((by decide : 1 ≤ 5).trans hd)
    (metered_of_rates (tables main r hd) (tables_priced main r hd)
      (fun N _ => prices_bound (N := N) r hd))

end GI.Enumeration.Table

/-!
# Exact traversal of one prepared stabilizer table

This is the computation between radical preparation and restoration of
the original coordinates. Its reply is already compact. For arbitrary
answers we bound the local work, the number of requests and the size of
each request separately.
-/

namespace GI.Enumeration.Table

variable (main : GI.CFSG.Factors)

open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Enumeration GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G} {t : Tables.Input G}
    (r : Rates) (hd : 5 ≤ d) (x : Residual R t 10)

def visit : Cmd R (callerRates r) t (Tables.Answer x.acting) :=
  Power.resize R (innerRates r d) t 13 (Power.size R t 13)
    (traverse main r hd x (prepare r (task x).image))

theorem visit_expand :
    (primitive main r d hd).expand R t x =
      .charge (setup r x (prepare r (task x).image))
        ((visit main r hd x).bind fun z => .done (x.restore z)) := rfl

variable (f : Replies R (callerRates r) t)

theorem visit_compact : Compact s ((visit main r hd x).run f) := by
  let P := prepare r (task x).image
  let g := Power.induced R (innerRates r d) t 13 (Power.size R t 13) f
  have hv := Power.resize_run R (innerRates r d) t 13 (Power.size R t 13) (traverse main r hd x P) f
  apply Eq.mpr (congrArg (Compact s) hv)
  exact assemble_compact main (x := (task x).image) (task x).projection (Power.scope x.scope t 13)
    (baseRates r d) t hd P.z P.path g x.action (task x).low_eq.le x.restricted

theorem visit_restore :
    x.restore ((visit main r hd x).run f) = ((primitive main r d hd).expand R t x).run f := by
  rw [visit_expand, Query.run, Query.run_bind, Query.run]

theorem visit_requests :
    (visit main r hd x).requests f = ((primitive main r d hd).expand R t x).requests f := by
  rw [visit_expand, Query.requests, Query.requests_bind, Query.requests, List.append_nil]

theorem visit_cost :
    (visit main r hd x).localCost f ≤ ((primitive main r d hd).expand R t x).localCost f := by
  rw [visit_expand, Query.localCost, Query.localCost_bind, Query.localCost, Nat.add_zero]
  exact Nat.le_add_left _ _

theorem visit_scale : workScale d ≤ ((primitive main r d hd).expand R t x).localCost f :=
  work_le_expand main r hd x f

theorem visit_within (hc : SmallCells s x.c) :
    let W := (priceScale r).eval (workScale d) (t.measure R)
    Query.Within (fun q => q.val.measure R) f (visit main r hd x) ⟨W, W, W⟩ := by
  intro W
  obtain ⟨hw, hn, hb⟩ := expand_within main r hd x f hc
  have bound := scale_bound r hd (t.measure R)
  refine ⟨(visit_cost main r hd x f).trans (hw.trans
    ((PrimitiveCost.work R t (finalRates r d) 10).trans bound)), ?_, ?_⟩
  · rw [visit_requests]
    exact hn.trans ((PrimitiveCost.calls R t (finalRates r d) 10).trans bound)
  intro q hq
  rw [visit_requests] at hq
  exact (hb q hq).trans ((PrimitiveCost.bits R t (finalRates r d) 10).trans bound)

end GI.Enumeration.Table

/-!
# The precise remaining prepared-table calculation

The caller puts the unary enumeration scale, degree, packet size, radical
description and adjusted table in register zero. The block returns the
numbered compact answer there. Its call log is the exact ordered log of
the prepared traversal, consisting entirely of ordinary pairs.
-/

namespace GI.Enumeration.Table

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.Tables

structure PreparedBlock (deg k : ℕ) (r : Rates) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ (main : GI.CFSG.Factors) d (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (callerRates r)),
    (∀ q : w.FirstTask h hf (callerRates r), q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      ∀ s, (localPort (deg + 13)).prepared d s → s.reg (30 + deg) = Orbits.bits w h hf →
        s.reg (42 + deg) = (adjustInput x).reverse →
        LocalRun (Resolve.rawPort k w h hf f) code (s.set 0 (Layers.Enumeration.prepared x r))
          (s.set 0 (AdjustedBlock.answer x ((visit main r hd x).run f))) ((visit main r hd x).requests f)
          (A * (Layers.Enumeration.reserve x) ^ b)

namespace PreparedBlock

variable (main : GI.CFSG.Factors) {d deg k : ℕ} {r : Rates} (hd : 5 ≤ d)
    {w : Graph.Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    (f : w.FirstReplies h hf (callerRates r))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)

def budget :=
  longCost 10 w h hf f ((primitive main r d hd).expand (w.firstBase h hf) (w.firstTable h hf) x)
    (adjustInput x)

theorem positive : 0 < budget main hd f x := by
  unfold budget longCost Orbits.cost
  omega

theorem reserve_bound (hx : x.Valid) :
    Layers.Enumeration.reserve x ≤ (2 * 16 ^ 28) * (budget main hd f x) ^ 28 := by
  let N := budget main hd f x
  have h₁ : workScale d + (Orbits.bits w h hf).length + d + 2 ≤ N := by
    have := visit_scale main r hd x f
    unfold N budget longCost Orbits.cost
    omega
  have h₂ : Primitive.span (w.firstBase h hf) (w.firstTable h hf) ≤ 16 * N := by
    change 2 + d + (16 + (Orbits.bits w h hf).length) + _ ≤ _
    unfold N budget longCost Orbits.cost
    omega
  have h₃ := (Primitive.adjust_size x hx).trans (Nat.pow_le_pow_left h₂ 28)
  have h₄ : N ≤ (16 * N) ^ 28 := (Nat.le_mul_of_pos_left N (by decide : 0 < 16)).trans
    (Nat.le_self_pow (by decide) _)
  change workScale d + (Orbits.bits w h hf).length + d + (adjustOutput x).length + 2 ≤
    2 * 16 ^ 28 * N ^ 28
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  omega

end PreparedBlock

end GI.Enumeration.Table

/-!
# Prepending the actual radical launch

The local polynomial bound comes from the reserve already charged
inside the primitive expansion. The launch itself issues no calls.
The traversal returns exactly the pre-restoration answer expected by
the existing adjusted-table wrapper.
-/

noncomputable section

namespace GI.Enumeration.Table.PreparedBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Enumeration GI.Tables

def program (deg : ℕ) (r : Rates) (body : Block) : Block :=
  .seq (.basic (Launch.program deg r)) body

variable {deg k : ℕ} {r : Rates} (B : PreparedBlock deg k r)

def factor :=
  1 + Launch.coefficient deg r * (2 * 16 ^ 28) ^ Launch.exponent deg r +
    B.A * (2 * 16 ^ 28) ^ B.b

def power := 28 * max (Launch.exponent deg r) B.b

private theorem scaled {D N n K : ℕ} (h : n ≤ D * N ^ 28) (hn : 0 < N)
    (A e : ℕ) (he : e ≤ K) : A * n ^ e ≤ A * D ^ e * N ^ (28 * K) := by
  rw [Nat.mul_assoc, Nat.pow_mul]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.pow_le_pow_left h _)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos hn) he)

theorem price {N n : ℕ} (hn : 0 < N) (h : n ≤ (2 * 16 ^ 28) * N ^ 28) :
    1 + Launch.coefficient deg r * n ^ Launch.exponent deg r + B.A * n ^ B.b ≤
      B.factor * N ^ B.power := by
  rw [factor, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.pow_pos hn)
    (scaled h hn _ _ (le_max_left _ _))) (scaled h hn _ _ (le_max_right _ _))

def adjusted (main : GI.CFSG.Factors) : AdjustedBlock deg k (primitive main r) where
  code := program deg r B.code
  A := B.factor
  b := B.power
  run := by
    intro d hd w h hf f hv x hx D s hs ht saved hw
    refine ⟨(visit main r hd x).run f, visit_compact main r hd x f, visit_restore main r hd x f, ?_⟩
    have start := Layers.Enumeration.prepare_run hd x deg r s hs ht hw
    have body := B.run main d hd w h hf f hv x hx s hs ht saved
    rw [visit_requests] at body
    exact (LocalRun.after start body).mono (B.price (positive main hd f x) (reserve_bound main hd f x hx))

theorem adjusted_code (main : GI.CFSG.Factors) : (B.adjusted main).code = program deg r B.code := rfl

end GI.Enumeration.Table.PreparedBlock

end
