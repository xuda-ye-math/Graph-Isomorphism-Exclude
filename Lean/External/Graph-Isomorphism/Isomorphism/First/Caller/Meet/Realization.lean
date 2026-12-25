module

public import Isomorphism.First.Caller.Meet.Compatibility

@[expose] public section

/-!
# An orbit accumulator meeting a new answer

The table word in the outer frame is read-only. A missing operand
causes an immediate negative answer. Otherwise the only call in the
log is the original named one-block query.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits.Meet

open GI.RAM GI.Tables GI.RAM.First.Meet

variable {deg k d : ℕ} {r : Rates} {w : Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} {s : State}

theorem space (hs : Ready w h hf deg s) : Window.vacant (deg+9) (s.set 0 []) := by
  intro i hi
  by_cases h₀ : i = 0
  · subst i
    rfl
  rw [State.set_other _ h₀]
  exact hs.1.1 i (by omega)

theorem execute (E : Engine deg) (hk : deg+5 ≤ k) (hd : 1 ≤ d)
    (f : w.FirstReplies h hf r) (valid : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (a b : Tables.Answer w.baseGroup) (ha : Compact w.p a) (hb : Compact w.p b)
    (hs : Ready w h hf deg s) (hv : Window.vacant (deg+9) s) :
    let D := Pair.meet (w.firstBase h hf) hd r (w.firstTable h hf) a b
    ∃ m, Block.Eval (Resolve.rawPort k w h hf f) E.code
      (s.set 0 (wire w h hf a ++ wire w h hf b)) (s.set 0 (wire w h hf (D.run f)))
      m (D.requests f) ∧ m ≤ E.price (cost w h hf f D) := by
  intro D
  have hlen : (bits w h hf).length ≤ cost w h hf f D := by unfold cost; omega
  have hp : w.p ≤ cost w h hf f D :=
    le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      ((bits_lower (h := h) (hf := hf)).trans hlen)
  have size := source_size (w.firstBase h hf) ha hb hp
  cases a with
  | none => exact E.empty_run hv hs.2 hlen size (ask_empty _ _)
  | some x =>
    cases b with
    | none =>
      exact E.empty_run hv hs.2 hlen size
        (ask_missing (w.firstBase h hf) (w.firstTable h hf) (x.project (w.firstBase h hf).action))
    | some y =>
      let q := job w h hf x y hd r
      have call := invoke hd w h hf x y hk hs f
      have run := E.meet_run (w.firstBase h hf) (w.firstTable h hf) hv hs.2 hlen hp ha hb
        (port := Resolve.rawPort k w h hf f) (q := q) (z := f q) (valid q).2 call
      have out : D.run f = shrink (w.firstBase h hf)
          ((f q).map (GeneratorCoset.project (RAM.First.Meet.project d w.baseGroup))) :=
        read_eq (w.firstBase h hf) hd x y (f q)
      rw [out]
      exact run

noncomputable def build (deg k : ℕ) (r : Rates) (hk : deg+5 ≤ k) : Orbits.Meet deg k r := by
  let E := engine deg
  let price := E.price_bound.choose_spec.choose_spec
  refine ⟨E.code,E.price_bound.choose,E.price_bound.choose_spec.choose,?_⟩
  intro d hd w h hf f valid x y hx hy D s hs hw
  have run := execute E hk ((by decide : 1 ≤ 5).trans hd) f valid x y hx hy
    (hs.set (.inl rfl) []) (space hs)
  dsimp only at run
  rw [State.set_set,State.set_set,s.set_eq hw] at run
  obtain ⟨m,e,bound⟩ := run
  exact ⟨m,e,bound.trans (price _ (by unfold cost; omega))⟩

theorem build_code (deg k : ℕ) (r : Rates) (hk : deg+5 ≤ k) :
    (build deg k r hk).code = (engine deg).code := rfl

theorem available (deg k : ℕ) (r : Rates) (hk : deg+5 ≤ k) : Nonempty (Orbits.Meet deg k r) :=
  ⟨build deg k r hk⟩

end GI.Graph.FirstPlans.Frame.Orbits.Meet
