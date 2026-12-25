module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Dialogue
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale

@[expose] public section

/-!
# Separating work and calls for subgroup transport

The exact budget retains the two bases of the incoming service.
With a fixed monomial the work component also has a single quartic
bound. Neither bound changes the base used for outgoing bits or calls.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables GI.Bound GI.Quartic

def calls (r : Rates) (m : Monomial) := r.localPrice.calls.substitute m

def rawWork (r : Rates) (m : Monomial) (d n : ℕ) :=
  r.mixed.work.eval (Scales.mk d).F (m.eval (Scales.mk d).P n) +
    (calls r m).eval (Scales.mk d).P n * (fee r m).eval (Scales.mk d).P n

def work (r : Rates) (m : Monomial) :=
  (r.mixed.work.substitute m.asWork).plus ((calls r m).asWork.product (fee r m).asWork)

def rates (r : Rates) (m : Monomial) : Rates :=
  {r with localPrice := {r.localPrice with bits := bits r m}}

variable {G H α : Type} [Group G] [Group H] {k s d n n' : ℕ} {r r' : Rates}

theorem work_bound (r : Rates) (m : Monomial) (hd : 5 ≤ d) (hn : 2 ≤ n) :
    rawWork r m d n ≤ (work r m).eval (workScale d) n := by
  have lift (p : Monomial) : p.eval (Scales.mk d).P n ≤ p.asWork.eval (workScale d) n :=
    (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) n).trans
      (old_eval_le hd _ n)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  rw [Monomial.product_eval,Monomial.substitute_eval]
  exact Nat.add_le_add (r.mixed.work.monotone (old_work_le hd) (lift m))
    (Nat.mul_le_mul (lift _) (lift _))

variable (R : Numbered k s G) (T : Numbered k s H) (i : G →* H)
    (q : Dialogue d r n' G k α)

theorem transport_priced (hp : Priced R q) (hn : 2 ≤ n) (ht : T.gens.length ≤ n^12)
    (m : Monomial) (hs : n' ≤ m.eval (Scales.mk d).P n)
    (f : ∀ u : Call d r' n H k, u.val.Reply) :
    Query.Within (fun u => u.val.measure T) f (transport R T i q r' n)
      ⟨rawWork r m d n, (calls r m).eval (Scales.mk d).P n, (bits r m).eval (Scales.mk d).P n⟩ := by
  have h := Prices.within_mono (hp (Query.induced (resolve R T i r' n) f)) hs
  have hh := Query.Within.substitute h
    (inner := ⟨(fee r m).eval (Scales.mk d).P n, 1, (bits r m).eval (Scales.mk d).P n⟩)
    (fun w hw => priced R T i w f hn ht (by rw [input,Monomial.substitute_eval]; exact hw))
  simpa only [transport,Query.Limits.thenRun,Prices.limits,Rates.mixed,rawWork,
    calls,Monomial.substitute_eval,Nat.mul_one] using hh

end GI.Vector.Homogeneous.Terminal.Lift
