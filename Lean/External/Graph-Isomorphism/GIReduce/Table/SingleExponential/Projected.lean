module

public import GIReduce.Table.SingleExponential.Reduction
public import GIReduce.Bound.SingleExponential.Prices

@[expose] public section

/-!
# The full projected table at the request scale

The covering group may have a larger class parameter than its visible
quotient. Relabelling changes neither the presentation nor the ordered
responses. The price of the diagonal decoder is included for every
occurrence, including an unsuccessful intersection.
-/

namespace GI.SingleExponential.Table

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Bound
open GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n d : ℕ} {μ : G →* L}

private theorem translated {r : Rates} {e b : ℕ}
    (M : Row.Enumeration.Service d r e b) (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L) (hv : Visible μ t)
    (hsmall : k ≤ d+s) (hn : t.measure R ≤ n) :
    let a := Row.Enumeration.outer r e b
    let v := Row.Enumeration.rates r.operation a
    ∀ f : ∀ w : Call d v n G k, w.val.Reply,
      Query.Within (fun w => w.val.measure R) f
        (Translate.Enumeration.apply (Row.Enumeration.program M R t hd hk hg hv))
        (v.limits (Scales.mk d) n) := by
  intro a v f
  have hW : 2 ≤ Row.Enumeration.amount d a (t.measure R) :=
    ((by decide : 2 ≤ 16).trans ((t.min_measure R).trans
      (Nat.le_mul_of_pos_left _ (Scales.mk d).P_pos))).trans
      (Nat.le_self_pow (by unfold a Row.Enumeration.outer Row.Enumeration.exponent; omega) _)
  have he := Translate.Enumeration.within _ f
    (Row.Enumeration.program_cost M R t hd hk hg hv _ hsmall) hW
  have hb : Row.Enumeration.amount d a (t.measure R) ≤
      v.localPrice.calls.eval (Scales.mk d).P n := by
    rw [Row.Enumeration.amount,Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  apply Charges.raise he _ hb hb
  change Row.Enumeration.amount d a (t.measure R) ^ (1 + Translate.Enumeration.fee v + 1) ≤
    (Scales.mk d).P ^ (a * (1 + Translate.Enumeration.fee v + 1)) *
      n ^ (a * (1 + Translate.Enumeration.fee v + 1))
  rw [Row.Enumeration.amount,← Nat.pow_mul,Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)

private theorem general {r : Rates} {e b : ℕ}
    (M : Row.Enumeration.Service d r e b) (R : Numbered k s G) (μ : G →* L)
    (t : Tables.Input G) (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)
    (hv : Visible μ t) (hn : t.measure R ≤ n) :
    let v := Row.Enumeration.rates r.operation (Row.Enumeration.outer r e b)
    ∀ f : ∀ w : Call d v n G k, w.val.Reply,
      Query.Within (fun w => w.val.measure R) f
        (Row.Enumeration.general M R μ t hd hk hg hv hn).body
        (v.limits (Scales.mk d) n) := by
  intro v f
  apply Query.reindex_within
  exact translated M (Relabel.presentation d R) t hd (Nat.le_add_right _ _) hg hv le_rfl hn _

variable (main : GI.CFSG.Factors) (op : ℕ) (hd : 5 ≤ d) (R : Numbered k s G)
    (μ : G →* L) (t : Tables.Input G) (hk : d ≤ k) (hg : GammaHat d L)
    (hv : Visible μ t) (hn : t.measure R ≤ n)
    (f : ∀ w : Call d (Row.Enumeration.publicRates op) n G k, w.val.Reply)

theorem provider_priced :
    Query.Within (fun w => w.val.measure R) f
      (Row.Enumeration.provider main op hd R μ t hd hk hg hv hn).body
      ((Row.Enumeration.publicRates op).limits (Scales.mk d) n) :=
  general (Row.Enumeration.service (Row.seed op) hd main.aut) R μ t hd hk hg hv hn f

theorem provider_metered :
    Query.Within (fun w => w.val.measure R) f
      (Row.Enumeration.provider main op hd R μ t hd hk hg hv hn).body
      (GI.SingleExponential.limits (Row.Enumeration.publicRates op).mixed d n) := by
  have h := provider_priced main op hd R μ t hk hg hv hn f
  exact ⟨h.1.trans (as_work _ hd _),h.2⟩

end GI.SingleExponential.Table
