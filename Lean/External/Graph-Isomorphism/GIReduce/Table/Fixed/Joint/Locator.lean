module

public import GIReduce.Table.Fixed.Joint.Coordinates
public import GIReduce.Table.Fixed.ImagePrice

@[expose] public section

/-!
# Large labels from a group coordinate algorithm

The locator returns two-way coordinates and their construction fee.
The label preparation charge allows one pass per extension generator
and one for the marked sets. Each pass has a polynomial allowance in
the displayed degree for letter decoding and three-cycle tests. An
operation can include a coordinate conversion at the locator's work
rate as well as a group operation at the original rate.

These are query-level charges. Compiling the individual operations to
a machine must justify their corresponding rates separately.
-/

namespace GI.Tables.Fixed.Joint

open GI.Bound GI.Simple

variable {H : Type} [Group H] {s d k N a b e : ℕ} {x : Section d s H}

structure Locator (d a b : ℕ) where
  locate {H : Type} [Group H] {s : ℕ} (x : Section d s H) : Coordinates x a b × ℕ

namespace Locator

def preparation (r : Rates) (e : ℕ) :=
  ((Monomial.mk 0 4).product (PrimitiveCost.power ((auxiliaryCap e).plus ⟨0,0⟩) 8)).product
    ((Monomial.mk 0 r.operation).plus r.localPrice.work)

def rates (r : Rates) (e : ℕ) : Rates :=
  {supplement (supplement r (areaCap e)) (preparation r e) with auxiliary := auxiliaryCap e}

def charge (x : Section d s H) (r : Rates) (N : ℕ) (z : x.Labels) :=
  (x.extension.gens.length + 1) * (z.n + 1) ^ 8 *
    (N ^ r.operation + r.localPrice.work.eval (Scales.mk d).P N)

theorem estimate (r : Rates) {z : x.Labels} (hn : 16 ≤ N) (hs : s + 1 ≤ N) (hz : Shape z N e) :
    charge x r N z ≤ (preparation r e).eval (Scales.mk d).P N := by
  let P := (Scales.mk d).P
  have hp : 0 < P := (Scales.mk d).P_pos
  have h₂ : 2 ≤ N := by omega
  have he : x.extension.gens.length + 1 ≤ N ^ 4 := by
    have h := Nat.pow_le_pow_left (show s ≤ N by omega) 2
    exact Size.plus h₂ (x.extension_length.trans (Size.add h₂ h h))
      (Size.one (show 1 ≤ N by omega))
  have hl : Nat.clog 2 N + 1 ≤ N := by
    have hh : N ≤ 2 ^ (N - 1) := le_trans (by omega) (Binary.succ_le_pow _)
    have := Nat.clog_le_of_le_pow hh
    omega
  have hu : z.n + 1 ≤ ((auxiliaryCap e).plus ⟨0,0⟩).eval P N := by
    apply le_trans _ (Monomial.plus_eval _ _ hp h₂)
    exact Nat.add_le_add (hz.degree.trans ((auxiliaryCap e).mono_size _ hl))
      (by simp [Monomial.eval])
  rw [preparation,Monomial.product_eval,Monomial.product_eval,PrimitiveCost.power_eval]
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul (by simpa [Monomial.eval] using he) (Nat.pow_le_pow_left hu _)
  · simpa [Monomial.eval,P] using
      (Monomial.plus_eval ⟨0,r.operation⟩ r.localPrice.work hp h₂)

variable (D : Locator d a b) (r : Rates) (hd : 5 ≤ d)
    (bound : SmallPresentations.{0} d (Scales.mk d).P a b)

def Priced :=
  ∀ {H : Type} [Group H] {s : ℕ} (x : Section d s H) (N : ℕ),
    16 ≤ N → s + 1 ≤ N → x.n ≤ N ^ 4 → Factor.ShortPower x.B x.U N →
      (D.locate x).2 ≤ r.localPrice.work.eval (Scales.mk d).P N

def builder (k : ℕ) : Builder d k where
  build x N hw :=
    let w := D.locate x
    let z := w.1.labels hd hw bound
    (some z, w.2 + charge x r N z)

theorem ready (h : D.Priced r) :
    (D.builder r hd bound k).Ready (rates r (sparseExponent a b + 1)) := by
  intro H _ s x N hw hn hs ht hh
  let z := (D.locate x).1.labels hd hw bound
  have hz : Shape z N (sparseExponent a b + 1) :=
    (D.locate x).1.shape hd hw bound hn ht hh
  have h₂ : 2 ≤ N := by omega
  have hp := (Scales.mk d).P_pos
  have hu := Monomial.plus_eval r.localPrice.work (areaCap (sparseExponent a b + 1)) hp h₂
  have hm := Monomial.plus_eval (r.localPrice.work.plus (areaCap (sparseExponent a b + 1)))
    (preparation r (sparseExponent a b + 1)) hp h₂
  refine ⟨z,rfl,hz.degree,?_,?_⟩
  · exact hz.area.trans ((Nat.le_add_left _ _).trans (hu.trans ((Nat.le_add_right _ _).trans hm)))
  exact (Nat.add_le_add ((h x N hn hs ht hh).trans ((Nat.le_add_right _ _).trans hu))
    (estimate r hn hs hz)).trans hm

end Locator

end GI.Tables.Fixed.Joint
