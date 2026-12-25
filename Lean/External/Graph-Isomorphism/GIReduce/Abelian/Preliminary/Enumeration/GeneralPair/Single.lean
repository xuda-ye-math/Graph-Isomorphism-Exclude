module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Controller
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Trivial

@[expose] public section

/-!
# Charging one packed ordinary visit

The residual and center branches together have a larger reserve than
a single ordinary visit. The same conditional interface therefore
works for the trivial and the inexpensive cases.
-/

noncomputable section

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration GeneralCenters

universe i u v

variable {n d k : ℕ} {H Q I G : Type} [Group H] [Group Q] [Group G] [DecidableEq H]
    [DecidableEq I] {C : Cover.Chart H Q I n} {q : H →* G} {z : Test H}
    {gate : Prop} {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    {go : Mixed.Respond R T k X node} {m : ℕ}

theorem one_third (w : ℕ) : w / 3 ≤ reserve w := Nat.le_add_left _ _

theorem balance {F : Branch.{u,v,0}} {a : F.Node} {l : List (F.Child a)}
    (hk : (F.label a).kind = .preliminary) (hm : F.mass a = m)
    (h : (l.map (fun x => F.mass (F.next a x) ^ 4)).sum ≤
      (↑(GI.CFSG.Scale.ledger * m : ℕ) : ℝ)^4 + 32 * (↑(0 : ℕ) : ℝ)^4) : F.Allowance a l := by
  rw [Branch.Allowance,hk,ite_eq_right (by decide)]
  apply h.trans
  rw [hm,Nat.cast_mul,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),
    mul_zero,add_zero,mul_pow]
  have hc : GI.CFSG.Scale.ledger^4 ≤ 2^GI.CFSG.Scale.branchBits :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans_eq GI.CFSG.Scale.ledger_fourth
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

def enumerationSingle (p : Cover.Chart.Cut.EnumerationPacked C q z gate True go (GI.CFSG.Scale.ledger * m))
    (hk : ((Mixed.family R k X).label node).kind = .preliminary)
    (hm : (Mixed.family R k X).mass node = m) :
    Conditional go z gate n (reserve (work T j)) (reserve (calls T j)) where
  body := p.fragment.body
  visits := p.fragment.visits
  valid f := p.fragment.valid f trivial
  compact := p.compact
  localCost f := (p.fragment.localCost f trivial).trans (Nat.add_le_add_right (one_third _) _)
  requests f := (p.fragment.requests f trivial).trans (Nat.add_le_add_right (one_third _) _)
  balanced f := balance hk hm (p.fragment.fourth f trivial)

end GI.Abelian.Preliminary.GeneralPair
