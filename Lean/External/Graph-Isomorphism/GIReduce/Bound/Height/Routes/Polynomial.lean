module

public import GIReduce.Bound.Height.Routes.Price
public import GIReduce.Bound.Height.Initial.Mass

@[expose] public section

/-!
# Fixed exponents for the routed dialogue

The two series act on frames of different degrees. Both are priced
in the measure of the original frame. The factor for the number of
routing steps uses the logarithmic mass bound of the original cover.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d a k b : ℕ} {j : Internal d} {c : Rules} {r : Tables.Rates}

namespace Router

def work (b a : ℕ) (r : Tables.Rates) (fee : Monomial) : Monomial :=
  ((((Monomial.mk 0 2).product fee).plus (Series.price b)).plus
    ((Series.price b).substitute ⟨0,15⟩)).plus
      ((Monomial.mk 0 4).product (Stage.rowsWork a r))

def calls (a : ℕ) (r : Tables.Rates) : Monomial :=
  (Monomial.mk 0 4).product (Stage.rowsCalls a r)

theorem duplicate (j : Internal d) : (2*j.degree+2)^5 ≤ j.measure^15 := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  have he : 2*j.degree+2 ≤ j.measure^3 :=
    Tables.Size.plus h (Tables.Size.mul (Tables.Size.one h)
      (Tables.Size.one j.degree_le_measure)) (Tables.Size.one h)
  exact (Nat.pow_le_pow_left he 5).trans_eq (pow_mul j.measure 3 5).symm

theorem length (F : Frame j) : 7+6*F.taskMass ≤ j.measure^4 :=
  Tables.Size.plus ((by decide : 2 ≤ 16).trans j.min_measure)
    (Tables.Size.one ((by decide : 7 ≤ 16).trans j.min_measure))
    (Tables.Size.mul (Tables.Size.one ((by decide : 6 ≤ 16).trans j.min_measure))
      F.taskMass_measure)

theorem total (F : Frame j) (b a : ℕ) (r : Tables.Rates) (fee : Monomial) :
    F.routingWork b (fee.eval (Scales.mk d).F j.measure) a r ≤
      (work b a r fee).eval (Scales.mk d).F j.measure := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  have hp := (Scales.mk d).F_pos
  have h₁ : 17 ≤ j.measure^2 :=
    (by decide : 17 ≤ 16^2).trans (Nat.pow_le_pow_left j.min_measure 2)
  refine le_trans ?_ (Monomial.plus_eval _ _ hp h)
  refine Nat.add_le_add (le_trans ?_ (Monomial.plus_eval _ _ hp h)) ?_
  · refine Nat.add_le_add (le_trans ?_ (Monomial.plus_eval _ _ hp h)) ?_
    · rw [Monomial.product_eval]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa [Monomial.eval] using h₁)) _
    rw [Monomial.substitute_eval]
    exact Monomial.mono_size _ _ (by simpa [Monomial.eval] using duplicate j)
  rw [Monomial.product_eval]
  exact Nat.mul_le_mul_right _ (by simpa [Monomial.eval] using length F)

theorem external (F : Frame j) (a : ℕ) (r : Tables.Rates) :
    F.routingCalls a r ≤ (calls a r).eval (Scales.mk d).P j.measure := by
  rw [calls,Monomial.product_eval]
  exact Nat.mul_le_mul_right _ (by simpa [Monomial.eval] using length F)

end Router

variable (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d) (A : AffineSolver d k)
    (ha : A.Priced b) (fee : Monomial) (R : Router j a r c)
    (recursiveCalls : F.Recalls ht hd k c) (f : F.ShortAnswers c)

theorem routed_priced :
    let n := fee.eval (Scales.mk d).F j.measure
    let l := F.visited ht hd A ha n R recursiveCalls f
    (F.routed ht hd A ha n R recursiveCalls).localCost f ≤
      (Router.work b a r fee).eval (Scales.mk d).F j.measure +
        (l.map (fun p => (recursiveCalls p).localCost f)).sum ∧
    ((F.routed ht hd A ha n R recursiveCalls).requests f).length ≤
      (Router.calls a r).eval (Scales.mk d).P j.measure +
        (l.map (fun p => ((recursiveCalls p).requests f).length)).sum :=
  ⟨(F.routed_work ht hd A ha _ R recursiveCalls f).trans (Nat.add_le_add_right
      (Router.total F b a r fee) _),
    (F.routed_calls ht hd A ha _ R recursiveCalls f).trans (Nat.add_le_add_right
      (Router.external F a r) _)⟩

end GI.Faithful.Ordinary.Frame
