module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Chain

@[expose] public section

/-!
# Fixed mixed and request rates of the active step

Resolving the elementary top branches adds a polynomial amount
of work per pending request. All further recursive costs remain
separate and retain their order and multiplicity.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {a k b : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    (A : GI.Faithful.Inflated.AffineSolver d k) (ha : A.Priced b) (fee : Monomial)
    (L : Router u a r c)
    {v w : Monomial} {g : ∀ q : F.Open ht hd k, R.ShortProgram C q.Reply}
    (U : ∀ p : F.Pending ht hd k, Resolve v w g p)
    (f : R.ShortAnswers C)


def activeRate (p q : Monomial) := p.plus ((Monomial.mk 0 5).product q)

def activeWork (b a : ℕ) (r : Tables.Rates) (fee v : Monomial) :=
  activeRate (Router.work b a r fee) v

def activeCalls (a : ℕ) (r : Tables.Rates) (w : Monomial) :=
  activeRate (Router.calls a r) w

theorem active_rate {T : ℕ} (hT : 0 < T) (p q : Monomial) {n t z l : ℕ}
    (hl : l ≤ (7+6*F.taskMass)*2)
    (ht : t ≤ p.eval T u.measure + z)
    (hz : z ≤ l * q.eval T u.measure + n) :
    t ≤ (activeRate p q).eval T u.measure + n := by
  have h2 := (by decide : 2 ≤ 16).trans u.min_measure
  have h₁ : l ≤ (Monomial.mk 0 5).eval T u.measure := by
    rw [Monomial.eval,pow_zero,one_mul,pow_succ]
    exact hl.trans (Nat.mul_le_mul (Router.length F) h2)
  apply (ht.trans (Nat.add_le_add_left hz _)).trans
  rw [← Nat.add_assoc]
  apply Nat.add_le_add_right
  apply le_trans _ (Monomial.plus_eval _ _ hT h2)
  rw [Monomial.product_eval]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h₁) _

theorem active_priced :
    let n := fee.eval (Scales.mk d).F u.measure
    let D := B.applied A ha n L U
    let l := B.activeVisits A ha n L U f
    D.body.localCost f ≤ (activeWork b a r fee v).eval (Scales.mk d).F u.measure +
      (l.map (fun q => (g q).localCost f)).sum ∧
    (D.body.requests f).length ≤ (activeCalls a r w).eval (Scales.mk d).P u.measure +
      (l.map (fun q => ((g q).requests f).length)).sum := by
  intro n D l
  have hl := B.network_length A ha n L (fun p => (U p).body) f
  obtain ⟨hx,hy⟩ := B.network_priced A ha L (fun p => (U p).body) f fee
  constructor
  · apply active_rate (Scales.mk d).F_pos _ _ hl hx
    exact Route.price_flat _ _ _ _ (fun p => (U p).work f)
  apply active_rate (Scales.mk d).P_pos _ _ hl hy
  exact Route.price_flat _ _ _ _ (fun p => (U p).calls f)

end GI.Faithful.Ordinary.Frame.Bridge
