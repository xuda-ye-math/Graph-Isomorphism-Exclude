module

public import Isomorphism.Quartic.Graph.Intersections
public import Isomorphism.Quartic.Graph.First
public import Isomorphism.Quartic.Graph.Simulation
public import Isomorphism.First.Caller.Frame

@[expose] public section

/-!
# Linking a table caller with one quartic intersection program

The concrete call log pays for all repetitions. The unit-coefficient
budget is used inside the dialogue and the intersection multiplier is
charged at the outer link. The final register permutation is free.
-/

namespace GI.Quartic.Table

open GI.RAM GI.Graph.FirstPlans GI.Tables GI.Bound

variable {k : ℕ}

theorem Intersections.polynomial (I : Intersections k) (d : ℕ) (hd : 5 ≤ d) :
    ∃ g : Graph.FirstPlans.Answers d, Valid g ∧
      Block.Implements I.program (port (Alternative.Direct.inner k) g)
        (fee (fun x : Faithful.Input d => x.degree)
          (fun x => QuarticBudget 1 I.a I.b x.degree d) d I.C 1) := by
  obtain ⟨g, hg, h⟩ := I.execute d hd
  refine ⟨g, hg, ?_⟩
  intro x s t hst
  obtain ⟨n, run, price⟩ := h x s t hst
  refine ⟨n, run, price.trans ?_⟩
  simp only [fee, Nat.pow_one, QuarticBudget, Nat.one_mul, Nat.mul_assoc]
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
        (fun x => QuarticBudget 1 I.a I.b x.degree d) (priced d hd)
        (a := I.a) (b := I.b) (fun _ => le_rfl)
      refine ⟨u, exec, cost.trans ?_⟩
      apply le_trans _ (QuarticBudget.overhead (L.A + I.C) j full)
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

end GI.Quartic.Table
