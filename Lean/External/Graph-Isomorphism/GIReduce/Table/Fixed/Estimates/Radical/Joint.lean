module

public import GIReduce.Table.Fixed.Estimates.Radical.MarkedPrice

@[expose] public section

/-!
# The nonaffine merge under an automorphism order bound alone

The same order-only locator also supplies the joint labels used by
a direct nonabelian chief-factor merge. No short generating list of
an abstract simple group is an input.
-/

namespace GI.Tables.Fixed.Joint.OrderLocator

open GI.Bound GI.Simple GI.Tables.Label

variable {H : Type} [Group H] {d k s N a t : ℕ} {x : Section d s H}
    (r : Rates) (hd : 5 ≤ d) (hw : x.Wide N k)

def labels (cap : Radical.LocalCap d a t) : Coordinates x a 0 → x.Labels
  | .numbered z h =>
    let hs : Nat.card z.T ≤ (Scales.mk d).P ^ sparseExponent a 0 := by
      rwa [Nat.card_congr z.number,Nat.card_fin]
    (Sparse.columnBy z.number z.coordinates z.positive (2 ^ t)
      (.inl (cap z.T (x.embeds z.coordinates z.positive) hs))).labels
  | .letters z => z.labels hd hw

theorem shape (cap : Radical.LocalCap d a (Radical.narrow d a)) (z : Coordinates x a 0)
    (hn : 16 ≤ N) (ht : x.n ≤ N ^ 4) (hs : Factor.ShortPower x.B x.U N) :
    Shape (labels hd hw cap z) N (sparseExponent a 0 + 1) := by
  cases z with
  | letters z => exact z.shape hd hw hn ht hs (by omega)
  | numbered z h =>
    have hv := x.width z.coordinates hs
    constructor
    · exact Shape.points hn hv
        (h.trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (Nat.le_succ _)))
    change allowance (2 * z.count) (Nat.clog 2 (2 ^ Radical.narrow d a)) ≤ _
    rw [Nat.clog_pow _ _ (by decide)]
    exact Shape.sparse hn hv (by omega)

variable (aut : ExceptionalAut.{0} d a)

def builder (k : ℕ) : Builder d k where
  build x N hw :=
    let w := (locate r hd aut.order).locate x
    let z := labels hd hw (Radical.LocalCap.narrow_bound aut) w.1
    (some z,w.2 + Locator.charge x (rates r a) N z)

def finalRates (r : Rates) (a : ℕ) :=
  Locator.rates (rates r a) (sparseExponent a 0 + 1)

theorem ready : (builder r hd aut k).Ready (finalRates r a) := by
  intro H _ s x N hw hn hs ht hh
  let w := (locate r hd aut.order).locate x
  let z := labels hd hw (Radical.LocalCap.narrow_bound aut) w.1
  let e := sparseExponent a 0 + 1
  have hz : Shape z N e := shape hd hw _ w.1 hn ht hh
  have h₂ : 2 ≤ N := by omega
  have hp := (Scales.mk d).P_pos
  have hu := Monomial.plus_eval (rates r a).localPrice.work (areaCap e) hp h₂
  have hm := Monomial.plus_eval ((rates r a).localPrice.work.plus (areaCap e))
    (Locator.preparation (rates r a) e) hp h₂
  refine ⟨z,rfl,hz.degree,?_,?_⟩
  · exact hz.area.trans ((Nat.le_add_left _ _).trans (hu.trans ((Nat.le_add_right _ _).trans hm)))
  exact (Nat.add_le_add ((price r hd aut.order x hn hs).trans ((Nat.le_add_right _ _).trans hu))
    (Locator.estimate (rates r a) hn hs hz)).trans hm

end GI.Tables.Fixed.Joint.OrderLocator
