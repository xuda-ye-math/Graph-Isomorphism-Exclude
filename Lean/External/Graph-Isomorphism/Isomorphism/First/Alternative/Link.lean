module

public import Isomorphism.First.Alternative.Cost

@[expose] public section

/-!
# Linking a uniform compact routine to the first table

The caller still receives the same payload and runs the same block.
The compact program may choose a different correct coset packet and
has its own per-input charge. Both runtime bounds are composed along
the actual trace before passing to the graph controller.
-/

namespace GI.Graph.FirstPlans.Alternative

open GI.Bound GI.Tables GI.Faithful GI.RAM

variable {ctx inner : Interface} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}
    (caller : Caller ctx inner T) (hc : ∀ d hd, (T d hd).Correct)
    (ht : ∀ d hd, (T d hd).Priced) (a : Monomial)

/-- The total program is a literal link. In particular its code is
independent of the answers and numerical exponents used in the proof. -/
def payload (program : Program) (C b : ℕ)
    (exec : ∀ d, 5 ≤ d → ∃ (g : Answers d) (charge : Faithful.Input d → ℕ),
      Valid g ∧ (∀ x, charge x ≤ Budget 1 a.param a.size x.degree d) ∧
        Block.Implements program (port inner g)
          (fee (fun x : Faithful.Input d => x.degree) charge d C b)) :
    PayloadImplementation ctx where
  program := caller.code.link program
  C := (caller.A + C) * 3 ^ max caller.k (b + 1)
  a := ((work r a).param + 1) * max caller.k (b + 1)
  b := (4 * (work r a).size + 1) * max caller.k (b + 1)
  execute := by
    intro d hd w h hf
    obtain ⟨g, charge, hg, hp, impl⟩ := exec d hd
    obtain ⟨xs, perm, run⟩ := caller.run d hd w h hf g hg
    obtain ⟨he, hl⟩ := w.firstTrace_correct h hf _ (hc d hd)
      (w.firstPlan_trace h hf (T d hd) g hg perm)
    refine ⟨xs, he, hl, ?_⟩
    intro s hs hw
    obtain ⟨n, ev, hn⟩ := run s hs hw
    obtain ⟨m, hm, hprice⟩ := ev.realize impl
    refine ⟨m, hm, hprice.trans ?_⟩
    apply le_trans _ (Budget.overhead _ _ (first_cost a g charge hp hd (T d hd) (ht d hd) w h hf))
    exact linked_cost _ _ _ _ _ _ _ _ _ _ _ (w.firstPlan_degree h hf (T d hd) g) hn

/-- A driver supplies the reply and charge simultaneously. The sole
execution premise here concerns the compact intersection port. -/
def of_driver (D : ∀ d, 5 ≤ d → Driver (layout d) (fun x => x.Reply))
    (valid : ∀ d hd (x : Faithful.Input d), x.Good ((D d hd).solve x).answer)
    (bounded : ∀ d hd (x : Faithful.Input d),
      ((D d hd).solve x).tree.cost ≤ Budget 1 a.param a.size x.degree d)
    (program : Program) (C b : ℕ)
    (run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
      let y := (D d hd).solve x
      ∀ s, inner.prepared d s → s.reg inner.slot = x.payload.encode →
        RunsTo program s (s.set inner.slot (x.encodeReply y.answer))
          (C * (x.degree + 2 + d + y.tree.cost)^b)) :
    PayloadImplementation ctx :=
  payload caller hc ht a program C b (by
    intro d hd
    refine ⟨fun x => ((D d hd).solve x).answer, fun x => ((D d hd).solve x).tree.cost,
      valid d hd, bounded d hd, ?_⟩
    rintro x s _ ⟨hs, hw, rfl⟩
    exact run d hd x s hs hw)

end GI.Graph.FirstPlans.Alternative
