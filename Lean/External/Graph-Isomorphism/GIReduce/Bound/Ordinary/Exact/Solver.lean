module

public import GIReduce.Bound.Ordinary.Solver

@[expose] public section

/-!
# Exact top kernels at both structural entry points

Both the terminal cut and the trivial-top call supply a numbered
top with exactly the given kernel. Requiring that equality only at
the internal solver interface leaves the external services unchanged.
-/

namespace GI.Faithful.Ordinary

open GI.Bound

def Frame.Exact {d : ℕ} {j : Internal d} (F : Frame j) := F.top.ker = F.kernel

theorem whole_exact {d : ℕ} (j : Internal d) : (whole j).Exact :=
  le_antisymm (whole j).via (fun _ _ => rfl)

theorem cut_exact {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p) : t.frame.Exact := rfl

namespace Exact

structure Solver (c : Rules) (d : ℕ) where
  expand (j : Internal d) (F : Frame j) :
    F.Exact → Query (fun z : F.Request c => z.val.Reply) j.Reply

namespace Solver

variable {c : Rules} {d : ℕ} (A : Solver c d)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) (he : F.Exact) (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z ∈ (A.expand j F he).requests f, z.val.Good (f z)) →
      j.Good ((A.expand j F he).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (F : Frame j) (he : F.Exact) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F he)
      (c.prices.limits (Scales.mk d) j.measure)

variable (e : ℕ)

def second : LargeTop (c.parameters e) d where
  expand j _ := Query.reindex (asSecond e j) (A.expand j (whole j) (whole_exact j))

theorem second_correct (h : A.Correct) : (A.second e).Correct := by
  intro j _ f hf
  have he := Query.reindex_run (asSecond e j) f (A.expand j (whole j) (whole_exact j))
  have hr := Query.reindex_requests (asSecond e j) f (A.expand j (whole j) (whole_exact j))
  exact he.symm ▸ h j (whole j) (whole_exact j) (fun z => f (asSecond e j z)) (fun z hz =>
    hf (asSecond e j z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem second_priced (h : A.Priced) : (A.second e).Priced := by
  intro j _ f
  exact Query.reindex_within (asSecond e j) f (h j (whole j) (whole_exact j) (fun z => f (asSecond e j z)))

variable {x : Input d} (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)

def perform (hs : 1 ≤ x.degree) :
    Query (fun j : (c.parameters e).First x => j.val.Reply) x.Reply :=
  .charge (t.conversionFee e) <|
    ((A.expand _ t.frame (cut_exact t)).substitute (Ordinary.Solver.convert e t hs)).bind fun z => .done (t.recover z)

variable (f : ∀ j : (c.parameters e).First x, j.val.Reply)

theorem perform_correct (h : A.Correct)
    (hf : ∀ j ∈ (A.perform e t hs).requests f, j.val.Good (f j)) :
    x.Good ((A.perform e t hs).run f) := by
  simp only [perform, Query.run, Query.run_bind, Query.run_substitute]
  apply t.recover_good
  apply h
  intro z hz
  simp only [perform, Query.requests, Query.requests_bind, List.append_nil,
    Query.requests_substitute] at hf
  have hh := hf (asFirst t e hs z) (List.mem_flatMap.mpr ⟨z,hz,List.mem_cons_self⟩)
  exact z.val.extract_good _ hh

theorem perform_priced (hd : 5 ≤ d) (h : A.Priced) :
    Query.Within (fun j => j.val.measure) f (A.perform e t hs)
      ((c.initial e).limits (Scales.mk d) (x.degree+2)) := by
  let C := Scales.mk d
  have hm := t.promote.min_measure
  have hi := h _ t.frame (cut_exact t) (Query.induced (Ordinary.Solver.convert e t hs) f)
  have hv := Prices.within_substitute (q := Rules.conversion e) (rbits := fun j => j.val.measure)
    (show 2 ≤ C.d by change 2 ≤ d; omega) (by omega) hi
    (fun z _ => Ordinary.Solver.convert_priced e t hs f z)
  obtain ⟨hw,hc,hb⟩ := hv
  simp only [Query.Within,perform,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil]
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (Monomial.plus_eval (Rules.initialization e)
      ((c.expanded e).work.substitute Rules.anchor) C.F_pos (by omega : 2 ≤ x.degree+2))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add ?_ (hw.trans ((c.expanded e).work.mono_size _ (anchor_le t _)))
    simpa only [Rules.initialization,Monomial.eval,Nat.pow_zero,Nat.one_mul]
      using t.conversionFee_bound e
  · change _ ≤ ((c.expanded e).calls.substitute Rules.anchor).eval C.P _
    rw [Monomial.substitute_eval]
    exact hc.trans ((c.expanded e).calls.mono_size _ (anchor_le t _))
  · intro j hj
    change _ ≤ ((c.expanded e).bits.substitute Rules.anchor).eval C.P _
    rw [Monomial.substitute_eval]
    exact (hb j hj).trans ((c.expanded e).bits.mono_size _ (anchor_le t _))

def first (hd : 5 ≤ d) : LargeCut (c.parameters e) d where
  expand x h := A.perform e (terminal hd x h.1) (Nat.le_of_lt h.1)

theorem first_correct (hd : 5 ≤ d) (h : A.Correct) : (A.first e hd).Correct :=
  fun _ _ f => A.perform_correct e _ _ f h

theorem first_priced (hd : 5 ≤ d) (h : A.Priced) : (A.first e hd).Priced :=
  fun _ _ f => A.perform_priced e _ _ f hd h

end Solver

end Exact
end GI.Faithful.Ordinary
