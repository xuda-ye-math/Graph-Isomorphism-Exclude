module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Focused
public import GIReduce.Bound.Height.Routes.Pending

@[expose] public section

/-!
# Paired comparisons on projected late rows

A projection can discard letters, rows or top generators. The
remaining rows keep their original upper bounds. The cover has
room for four copies of the current marked and top domains.
-/

namespace GI.Faithful.Linked.Paired

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame.Stage

variable {G Q : Type} [Group G] [Group Q] {d m s k n a e : ℕ}
    (x : Paired d m s k n G Q) {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

structure Displayed (F : Frame u) (a : ℕ) : Prop where
  width : x.width ≤ (inputPower a).eval (Scales.mk d).P u.measure
  classBound : GammaHat d G
  rows : ∀ i, Nat.card (x.B.fiber i) ≤ maxRow F a
  top : Nat.clog 2 (Nat.card Q) ≤ F.topLog
  marks : n ≤ F.markCount true

open GI.Tables.Size

theorem display_width (ord : ExceptionalOrder.{0} d a)
    (hm : m ≤ 4 * (F.degree + F.markCount true)) (hs : s ≤ F.degree)
    (hk : k ≤ n) (hn : n ≤ F.markCount true)
    (hg : x.generators.length ≤ m^2) (hq : x.numbered.gens.length ≤ s^2) :
    x.width ≤ (inputPower a).eval (Scales.mk d).P u.measure := by
  have hw := measure_le (j := u) a
  have h16 := u.min_measure.trans hw
  have h₂ := (by decide : 2 ≤ 16).trans h16
  have h₄ := (by decide : 4 ≤ 16).trans h16
  have h₁ := one ((by decide : 1 ≤ 16).trans h16)
  have hd := F.degree_le.trans (u.degree_le_measure.trans hw)
  have hf := mark_le (F := F) (b := true) ord
  have ht := hm.trans (mul (one h₄) (plus h₂ (one hd) (one hf)))
  have hp := hn.trans hf
  have hb := hs.trans hd
  have hc := Nat.pow_le_pow_left ht 2
  rw [← pow_mul] at hc
  rw [inputPower,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  apply (x.diagonal 1 1).width_le
  · exact h16.trans (Nat.le_self_pow (by decide) _)
  · exact up h₂ (plus h₂ ht h₁) (by decide)
  · exact up h₂ (plus h₂ (one hb) h₁) (by decide)
  · exact up h₂ (plus h₂ (one (hk.trans hp)) h₁) (by decide)
  · exact up h₂ (plus h₂ (mul (one hp) (one hp)) h₁) (by decide)
  · exact up h₂ (hg.trans hc) (by decide)
  exact up h₂ (hq.trans (Nat.pow_le_pow_left hb 2)) (by decide)

theorem displayed (ord : ExceptionalOrder.{0} d a)
    (hm : m ≤ 4 * (F.degree + F.markCount true)) (hs : s ≤ F.degree)
    (hk : k ≤ n) (hn : n ≤ F.markCount true)
    (hg : x.generators.length ≤ m^2) (hq : x.numbered.gens.length ≤ s^2)
    (hG : GammaHat d G) (hr : ∀ i, Nat.card (x.B.fiber i) ≤ maxRow F a)
    (ht : Nat.clog 2 (Nat.card Q) ≤ F.topLog) : x.Displayed F a :=
  ⟨x.display_width ord hm hs hk hn hg hq,hG,hr,ht,hn⟩

end GI.Faithful.Linked.Paired
