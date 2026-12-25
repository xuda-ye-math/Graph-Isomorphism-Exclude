module

public import GIReduce.Bound.Ordinary.Exact.Solver

@[expose] public section

/-!
# Unrestricted use of the two exact frames

An exact solver already accepts every terminal frame and every
whole-cover frame. Neither interface needs a failed shortcut test.
The original work prices are retained and both bounds hold against
arbitrary replies, including replies outside the correctness promise.
-/

namespace GI.Faithful

/-- Fixed before any input. Different selectors may use different
orders of valid kernel generators for the same numbered partition. -/
structure TerminalSelector where
  choose : ∀ {d : ℕ}, 5 ≤ d → (x : Input d) → 1 < x.degree → Terminal x cutMonomial

def initialSelector : TerminalSelector := ⟨fun hd x hs => terminal hd x hs⟩

end GI.Faithful

namespace GI.Faithful.Ordinary.Exact.Unrestricted

open GI.Bound

def parameters (c : Rules) (e : ℕ) (layers : Monomial) (direct : ℕ) : Parameters :=
  { (c.parameters e).withTests e with layers := layers, direct := direct }

variable (pick : TerminalSelector) {c : Rules} {d : ℕ} (hd : 5 ≤ d) (A : Solver c d)
    (e : ℕ) (layers : Monomial) (direct : ℕ)

def cut (hd : 5 ≤ d) : Cut (parameters c e layers direct) d where
  expand x hs _ := A.perform e (pick.choose hd x hs) (Nat.le_of_lt hs)

def wholeTop : TrivialTop (parameters c e layers direct) d where
  expand j := Query.reindex (asSecond e j) (A.expand j (whole j) (whole_exact j))

theorem cut_correct (ha : A.Correct) : (cut pick A e layers direct hd).Correct :=
  fun _ _ _ f => A.perform_correct e _ _ f ha

theorem whole_correct (ha : A.Correct) : (wholeTop A e layers direct).Correct := by
  intro j f hf
  have he := Query.reindex_run (asSecond e j) f (A.expand j (whole j) (whole_exact j))
  have hr := Query.reindex_requests (asSecond e j) f (A.expand j (whole j) (whole_exact j))
  exact he.symm ▸ ha j (whole j) (whole_exact j) (fun z => f (asSecond e j z)) (fun z hz =>
    hf (asSecond e j z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem cut_priced (hp : A.Priced) : (cut pick A e layers direct hd).Priced := by
  intro x hs _ f
  obtain ⟨hw,hc,hb⟩ := A.perform_priced e (pick.choose hd x hs) (Nat.le_of_lt hs) f hd hp
  refine ⟨?_,hc,hb⟩
  exact hw.trans ((Nat.le_add_left _ _).trans
    (Monomial.plus_eval (Unlisted.charge e) (c.initial e).work (Scales.mk d).F_pos
      (by omega : 2 ≤ x.degree+2)))

theorem whole_priced (hp : A.Priced) : (wholeTop A e layers direct).Priced := by
  intro j f
  have hw := Query.reindex_within (asSecond e j) f (bits := fun r => r.val.measure)
    (hp j (whole j) (whole_exact j) (fun z => f (asSecond e j z)))
  refine ⟨?_,hw.2⟩
  exact hw.1.trans ((Nat.le_add_left _ _).trans
    (Monomial.plus_eval (Unlisted.charge e) c.prices.work (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure)))

variable {layers direct e} (S : Services (parameters c e layers direct) d)

def services := { S with
  cut := cut pick A e layers direct hd
  ordinary := wholeTop A e layers direct }

theorem correct (ha : A.Correct) (hs : S.Correct) : (services pick hd A S).Correct :=
  ⟨cut_correct pick hd A _ _ _ ha,whole_correct A _ _ _ ha,hs.projection,hs.direct⟩

theorem priced (hp : A.Priced) (hs : S.Priced) : (services pick hd A S).Priced :=
  ⟨cut_priced pick hd A _ _ _ hp,whole_priced A _ _ _ hp,hs.projection,hs.direct⟩

end GI.Faithful.Ordinary.Exact.Unrestricted
