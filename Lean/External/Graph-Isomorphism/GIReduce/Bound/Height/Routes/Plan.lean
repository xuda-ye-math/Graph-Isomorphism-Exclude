module

public import GIReduce.Bound.Height.Routes.Pending

@[expose] public section

/-!
# A local route with a trace of its recursive calls

The local costs count only the work between calls. Both budgets are
valid on every trace. Correctness uses the service contracts at the
requests reached on that trace, including the short questions sent by
each visited recursive call.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound

variable {d a k : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}
    {c : Rules} {r : Tables.Rates}

def ValidShort {α : Type} (f : F.ShortAnswers c) (q : F.ShortProgram c α) : Prop :=
  ∀ y ∈ q.requests f, y.val.Good (f y)

structure Route (a : ℕ) (r : Tables.Rates) (recursiveCalls : F.Recalls ht hd k c)
    (α : Type) (good : α → Prop) (mass eqns : ℕ) where
  program : F.ShortProgram c α
  visits : F.ShortAnswers c → List (F.Pending ht hd k)
  valid : ∀ f, ValidShort f program →
    (∀ p ∈ visits f, ValidShort f (recursiveCalls p) → p.Good ((recursiveCalls p).run f)) →
    good (program.run f)
  count : ∀ f, (visits f).length ≤ 2
  charge : ∀ f, ((visits f).map Pending.allowance).sum ≤ mass
  equations : ∀ f, ((visits f).map Pending.equations).sum ≤ eqns
  work : ∀ f, program.localCost f ≤
    (Stage.rowsWork a r).eval (Scales.mk d).F j.measure +
      ((visits f).map (fun p => (recursiveCalls p).localCost f)).sum
  calls : ∀ f, (program.requests f).length ≤
    (Stage.rowsCalls a r).eval (Scales.mk d).P j.measure +
      ((visits f).map (fun p => ((recursiveCalls p).requests f).length)).sum

namespace Route

variable (a r) (recursiveCalls : F.Recalls ht hd k c)

def forward (p : F.Pending ht hd k) {mass eqns : ℕ}
    (hm : p.allowance ≤ mass) (he : p.equations ≤ eqns) :
    Route a r recursiveCalls p.Reply p.Good mass eqns where
  program := recursiveCalls p
  visits _ := [p]
  valid _ hf hr := hr p List.mem_cons_self hf
  count _ := by simp
  charge _ := by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hm
  equations _ := by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using he
  work _ := Nat.le_add_left _ _
  calls _ := Nat.le_add_left _ _

end Route

end GI.Faithful.Ordinary.Frame
