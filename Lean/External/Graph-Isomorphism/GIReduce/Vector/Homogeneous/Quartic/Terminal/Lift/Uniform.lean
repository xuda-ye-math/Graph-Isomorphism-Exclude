module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Tables
public import GIReduce.Bound.Quartic.Driver.Accounting

@[expose] public section

/-!
# Uniform prices for a degree-dependent table algorithm

The incoming rates may use a different power of the original scale
at each degree. A pointwise bound on each of work and count suffices.
Only the record format and the cost of one operation must stay fixed.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables GI.Bound GI.Quartic

def uniformWork (r0 : Rates) (m w0 c0 : Monomial) :=
  (w0.substitute m).plus ((c0.substitute m).product (fee r0 m))

variable {d n : ℕ} {r r' r0 : Rates} {w0 c0 m : Monomial}

theorem bits_eq (hb : r.localPrice.bits = r0.localPrice.bits) (m : Monomial) :
    bits r m = bits r0 m := by
  rw [bits,bits,input,input,hb]

theorem fee_eq (hb : r.localPrice.bits = r0.localPrice.bits)
    (hop : r.operation = r0.operation) (m : Monomial) : fee r m = fee r0 m := by
  rw [fee,fee,hop,bits_eq hb,input,input,hb]

theorem calls_bound (hd : 5 ≤ d) (hm : 16 ≤ m.eval (Scales.mk d).P n)
    (hc : ∀ j ≥ 16, r.localPrice.calls.eval (Scales.mk d).P j ≤ c0.eval (requestScale d) j) :
    (calls r m).eval (Scales.mk d).P n ≤ (c0.substitute m).eval (requestScale d) n := by
  rw [calls,Monomial.substitute_eval,Monomial.substitute_eval]
  exact (hc _ hm).trans (c0.mono_size _ (m.monotone (original_threshold hd) le_rfl))

theorem uniform_bound (hd : 5 ≤ d) (hn : 2 ≤ n) (hm : 16 ≤ m.eval (Scales.mk d).P n)
    (hb : r.localPrice.bits = r0.localPrice.bits) (hop : r.operation = r0.operation)
    (hw : ∀ j ≥ 16, r.mixed.work.eval (Scales.mk d).F j ≤ w0.eval (workScale d) j)
    (hc : ∀ j ≥ 16, r.localPrice.calls.eval (Scales.mk d).P j ≤ c0.eval (requestScale d) j) :
    rawWork r m d n ≤ (uniformWork r0 m w0 c0).eval (workScale d) n := by
  have h := (original_threshold hd).trans (request_le_work d)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  rw [rawWork,Monomial.product_eval,Monomial.substitute_eval,fee_eq hb hop]
  exact Nat.add_le_add ((hw _ hm).trans (w0.mono_size _ (m.monotone h le_rfl)))
    (Nat.mul_le_mul ((calls_bound hd hm hc).trans
      ((c0.substitute m).monotone (request_le_work d) le_rfl))
      ((fee r0 m).monotone h le_rfl))

variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] (A : MatchProvider r d)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L)
    (hd : 5 ≤ d) (hg : GammaHat d L) (hn : N.Bounds n)
    (m : Monomial) (r0 : Rates) (w0 c0 : Monomial)
    (hb : r.localPrice.bits = r0.localPrice.bits) (hop : r.operation = r0.operation)
    (hw : ∀ j ≥ 16, r.mixed.work.eval (Scales.mk d).F j ≤ w0.eval (workScale d) j)
    (hc : ∀ j ≥ 16, r.localPrice.calls.eval (Scales.mk d).P j ≤ c0.eval (requestScale d) j)
    (hbits : (bits r0 m).eval (Scales.mk d).P n ≤ r'.localPrice.bits.eval (Scales.mk d).P n)

def tablesUniform :
    TablesAt N μ n r' (m.eval (Scales.mk d).P n)
      ((uniformWork r0 m w0 c0).eval (workScale d) n) ((calls r m).eval (Scales.mk d).P n) :=
  fun {M} i hM t hv ht =>
    let h := (t.min_measure (Relative.presentation M)).trans ht
    (tablesRaw A N μ hd hg hn m (by rw [bits_eq hb]; exact hbits) i hM t hv ht).widen
      (uniform_bound hd ((by decide : 2 ≤ 16).trans hn.large) h hb hop hw hc) le_rfl

def tablesCapped :
    TablesAt N μ n r' (m.eval (Scales.mk d).P n)
      ((uniformWork r0 m w0 c0).eval (workScale d) n) ((c0.substitute m).eval (requestScale d) n) :=
  fun {M} i hM t hv ht =>
    (tablesUniform A N μ hd hg hn m r0 w0 c0 hb hop hw hc hbits i hM t hv ht).widen le_rfl
      (calls_bound hd ((t.min_measure (Relative.presentation M)).trans ht) hc)

end GI.Vector.Homogeneous.Terminal.Lift
