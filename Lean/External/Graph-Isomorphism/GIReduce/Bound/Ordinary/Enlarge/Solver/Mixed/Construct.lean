module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Growth

@[expose] public section

/-!
# Structural uses of the mixed size bound

The principal case charges its support multiplicity against the
new mass before comparing widths. The normalization estimate
applies to presentations in which each retained part is paid for.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

variable {A : ℕ} {x y : State}

theorem compact_cover {l : List ℕ} (h : y.cover ≤ y.topDomain + l.sum)
    (hw : ∀ n ∈ l, n ≤ y.width) (hm : l.length ≤ y.mass) :
    y.cover ≤ y.topDomain + y.volume := by
  have hsum (q : List ℕ) (h : ∀ n ∈ q, n ≤ y.width) :
      q.sum ≤ y.width * q.length := by
    induction q with
    | nil => simp
    | cons n q ih =>
      rw [List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (y.width * q.length)]
      exact Nat.add_le_add (h n List.mem_cons_self) (ih fun m hm => h m (List.mem_cons_of_mem _ hm))
  exact h.trans (Nat.add_le_add_left
    ((hsum l hw).trans (Nat.mul_le_mul_left y.width hm)) _)

namespace Growth

theorem same_width (hm : y.mass ≤ GI.CFSG.Scale.massGrowth*x.mass) (hw : y.width ≤ x.width) :
    y.volume ≤ GI.CFSG.Scale.massGrowth*x.volume := by
  apply (Nat.mul_le_mul hw hm).trans
  rw [mul_left_comm]
  exact le_rfl

theorem quotient (hm : y.mass ≤ GI.CFSG.Scale.massGrowth*x.mass)
    (hd : y.topDomain ≤ x.topDomain) (hw : y.width ≤ x.width)
    (hc : y.cover ≤ GI.CFSG.Scale.massGrowth*x.cover) : Growth A x y where
  mass := hm
  domain := (hd.trans (x.domain_le A)).trans (Nat.le_mul_of_pos_left _ (by decide))
  parts := Or.inl (same_width hm hw)
  cover := Or.inl hc

theorem reset (hm : y.mass ≤ GI.CFSG.Scale.massGrowth*x.mass)
    (hd : y.topDomain ≤ x.topDomain) (hw : y.width ≤ y.cover)
    (hc : y.cover ≤ x.topDomain + 2*(A*x.mass)) : Growth A x y where
  mass := hm
  domain := (hd.trans (x.domain_le A)).trans (Nat.le_mul_of_pos_left _ (by decide))
  parts := Or.inr (by unfold State.weight; omega)
  cover := Or.inr (Or.inr (by unfold State.weight; omega))

theorem principal {s : ℕ} (hm : y.mass ≤ GI.CFSG.Scale.massGrowth*x.mass)
    (hd : y.topDomain ≤ x.topDomain) (hw : y.width ≤ s*x.width)
    (hp : s*y.mass ≤ GI.CFSG.Scale.massGrowth*x.mass)
    (hc : y.cover ≤ y.topDomain + y.volume) : Growth A x y where
  mass := hm
  domain := (hd.trans (x.domain_le A)).trans (Nat.le_mul_of_pos_left _ (by decide))
  parts := Or.inl (by
    apply (Nat.mul_le_mul_right _ hw).trans
    rw [Nat.mul_comm s x.width,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left x.width hp).trans_eq (mul_left_comm _ _ _))
  cover := Or.inr (Or.inl hc)

theorem attachment (hA : 0 < A) (hm : y.mass ≤ GI.CFSG.Scale.massGrowth*x.mass)
    (hd : y.topDomain ≤ x.topDomain + x.mass) (hw : y.width ≤ x.width)
    (hc : y.cover ≤ y.topDomain + y.volume) : Growth A x y where
  mass := hm
  domain := hd.trans ((Nat.add_le_add (x.domain_le A) (x.mass_le A hA)).trans_eq
    (two_mul _).symm)
  parts := Or.inl (same_width hm hw)
  cover := Or.inr (Or.inl hc)

end Growth

end Mixed

end GI.Faithful.Ordinary.Frame
