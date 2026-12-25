module

public import GIReduce.Vector.Homogeneous.Enumeration.Lift.Transport
public import GITheory.Bound.Enumeration.Scale

@[expose] public section

/-!
# A common transport charge for all visible subframes

The table algorithm has a fixed request price in the logarithmic
scale. Its work and the work to transport every request are bounded by
a single polynomial in the enumeration scale.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift.Enumeration

open GI.Faithful GI.Tables GI.Bound GI.Enumeration

variable {p d n n' : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : GI.Vector.Affine.Frame.{0,0} p P d} {L : Type} [Group L]
    {μ : N.G →* L} {r r' : Rates} {t : Tables.Input M.G}
    (S : Subframe N μ M)

def stageRaw (hn : N.Bounds n) (m : Monomial) (hs : n' ≤ m.eval (Scales.mk d).P n)
    (q : Terminal.Enumeration.Match r d n' (Relative.presentation M) (μ.comp S.into) t)
    (hb : (bits r m).eval (Scales.mk d).P n ≤ r'.localPrice.bits.eval (Scales.mk d).P n) :
    Stage d n r' (Relative.presentation N) μ (t.Good (Fintype.card P))
      (rawWork r m d n) ((calls r m).eval (Scales.mk d).P n) where
  body := transport (Relative.presentation M) (Relative.presentation N) S.into q.body r' n
  valid := correct _ _ _ q.body q.plain μ S.inj S.full q.valid
  priced f := by
    have h := transport_priced (Relative.presentation M) (Relative.presentation N) S.into q.body
      q.priced ((by decide : 2 ≤ 16).trans hn.large) hn.gens m hs f
    exact ⟨h.1, h.2.1, fun w hw => (h.2.2 w hw).trans hb⟩

end GI.Vector.Homogeneous.Terminal.Lift.Enumeration

namespace GI.Vector.Homogeneous.Terminal.Lift.Enumeration

open GI.Faithful GI.Tables GI.Bound GI.Enumeration

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] {r r' : Rates}
    (A : Terminal.Enumeration.MatchProvider r d) (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (μ : N.G →* L) (hd : 5 ≤ d) (hg : GammaHat d L) (hn : N.Bounds n)
    (m : Monomial)
    (hb : (bits r m).eval (Scales.mk d).P n ≤ r'.localPrice.bits.eval (Scales.mk d).P n)

def tablesRaw :
    TablesAt N μ n r' (m.eval (Scales.mk d).P n) (rawWork r m d n)
      ((calls r m).eval (Scales.mk d).P n) :=
  fun {M} i _ t hv ht =>
    stageRaw i hn m le_rfl
      (A (Relative.presentation M) (μ.comp i.into) t hd (Nat.le_add_right _ _) hg hv ht) hb

end GI.Vector.Homogeneous.Terminal.Lift.Enumeration

namespace GI.Vector.Homogeneous.Terminal.Lift.Enumeration

open GI.Faithful GI.Tables GI.Bound GI.Enumeration

variable {d n : ℕ} {r r' r0 : Rates} {w0 c0 m : Monomial}

theorem calls_bound (hm : 16 ≤ m.eval (Scales.mk d).P n)
    (hc : ∀ j ≥ 16, r.localPrice.calls.eval (Scales.mk d).P j ≤ c0.eval (Scales.mk d).P j) :
    (calls r m).eval (Scales.mk d).P n ≤ (c0.substitute m).eval (Scales.mk d).P n := by
  rw [calls,Monomial.substitute_eval,Monomial.substitute_eval]
  exact hc _ hm

theorem uniform_bound (hd : 5 ≤ d) (hn : 2 ≤ n) (hm : 16 ≤ m.eval (Scales.mk d).P n)
    (hb : r.localPrice.bits = r0.localPrice.bits) (hop : r.operation = r0.operation)
    (hw : ∀ j ≥ 16, r.mixed.work.eval (Scales.mk d).F j ≤ w0.eval (workScale d) j)
    (hc : ∀ j ≥ 16, r.localPrice.calls.eval (Scales.mk d).P j ≤ c0.eval (Scales.mk d).P j) :
    rawWork r m d n ≤ (uniformWork r0 m w0 c0).eval (workScale d) n := by
  have h := request_le_work hd
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  rw [rawWork,Monomial.product_eval,Monomial.substitute_eval,fee_eq hb hop]
  exact Nat.add_le_add ((hw _ hm).trans (w0.mono_size _ (m.monotone h le_rfl)))
    (Nat.mul_le_mul ((calls_bound hm hc).trans
      ((c0.substitute m).monotone h le_rfl))
      ((fee r0 m).monotone h le_rfl))

variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] (A : Terminal.Enumeration.MatchProvider r d)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L)
    (hd : 5 ≤ d) (hg : GammaHat d L) (hn : N.Bounds n)
    (m : Monomial) (r0 : Rates) (w0 c0 : Monomial)
    (hb : r.localPrice.bits = r0.localPrice.bits) (hop : r.operation = r0.operation)
    (hw : ∀ j ≥ 16, r.mixed.work.eval (Scales.mk d).F j ≤ w0.eval (workScale d) j)
    (hc : ∀ j ≥ 16, r.localPrice.calls.eval (Scales.mk d).P j ≤ c0.eval (Scales.mk d).P j)
    (hbits : (bits r0 m).eval (Scales.mk d).P n ≤ r'.localPrice.bits.eval (Scales.mk d).P n)

def tablesUniform :
    TablesAt N μ n r' (m.eval (Scales.mk d).P n)
      ((uniformWork r0 m w0 c0).eval (workScale d) n) ((calls r m).eval (Scales.mk d).P n) :=
  fun {M} i hM t hv ht =>
    let h := (t.min_measure (Relative.presentation M)).trans ht
    (tablesRaw A N μ hd hg hn m (by rw [bits_eq hb]; exact hbits) i hM t hv ht).widen
      (uniform_bound hd ((by decide : 2 ≤ 16).trans hn.large) h hb hop hw hc) le_rfl

end GI.Vector.Homogeneous.Terminal.Lift.Enumeration
