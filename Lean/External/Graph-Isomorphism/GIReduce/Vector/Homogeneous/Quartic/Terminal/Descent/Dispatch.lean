module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Solver
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Simple

@[expose] public section

/-!
# Assembling simple screens and principal leaves

Each positive simple module can request one principal pair or one
visible table. A product estimate allows the two call prices to be
changed independently before passing to the quartic request scale.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Descent

open GI.Faithful GI.Tables GI.Bound GI.Quartic GI.Vector.Affine.Job.Seed

variable {p d n a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {wp cp wt ct cp₀ ct₀ : Monomial}

abbrev PrincipalAt (N : Affine.Frame.{0,0} p P d) (μ : N.G →* L)
    (n : ℕ) (r : Rates) (wp cp : Monomial) :=
  ∀ {M : Affine.Frame.{0,0} p P d} (_i : Subframe N μ M), M.Bounds n →
    0 < M.dimension → M.action.Simple →
    ∀ y : M.VectorPair, Stage d n r (Relative.presentation N) μ y.Good
      (wp.eval (workScale d) n) (cp.eval (Scales.mk d).P n)

def combinedWork (a : ℕ) (wp wt : Monomial) := work (Nonprincipal.simpleWork a wp wt)

def combinedCalls (cp ct : Monomial) := calls (Nonprincipal.simpleCalls cp ct)

def paddedCalls (cp ct : Monomial) := (Monomial.mk 0 7).product (cp.product ct)

theorem calls_product (X n : ℕ) (hX : 0 < X) (hn : 0 < n) (cp ct : Monomial) :
    (combinedCalls cp ct).eval X n ≤ n^7 * (cp.eval X n * ct.eval X n) := by
  rw [combinedCalls,calls,Monomial.product_eval,Nonprincipal.simpleCalls]
  simp only [Monomial.plus,Monomial.eval,pow_zero,one_mul,pow_succ]
  have h₁ := Nat.pow_le_pow_right hX
    (show max cp.param ct.param ≤ cp.param + ct.param by omega)
  have h₂ := Nat.pow_le_pow_right hn
    (show max cp.size ct.size ≤ cp.size + ct.size by omega)
  rw [pow_add] at h₁ h₂
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ h₂)))
  exact le_of_eq (by ac_rfl)

theorem pairedCalls_le (hn : 16 ≤ n)
    (hp : cp.eval (Scales.mk d).P n ≤ cp₀.eval (requestScale d) n)
    (ht : ct.eval (Scales.mk d).P n ≤ ct₀.eval (requestScale d) n) :
    (combinedCalls cp ct).eval (Scales.mk d).P n ≤ (paddedCalls cp₀ ct₀).eval (requestScale d) n := by
  apply (calls_product _ _ (Scales.mk d).P_pos ((by decide : 0 < 16).trans_le hn) _ _).trans
  rw [paddedCalls, Monomial.product_eval, Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hp ht)

def screens (hd : 5 ≤ d) (aut : GI.Simple.ExceptionalAut.{0} d a)
    (A : PrincipalAt N μ n r wp cp)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n)) :
    Simple N μ n r (Nonprincipal.simpleWork a wp wt) (Nonprincipal.simpleCalls cp ct) :=
  fun i x h hn hs hx => Nonprincipal.simple hd aut T i h hs (A i h hn hs) x hx

def dispatch (hd : 5 ≤ d) (hn : N.Bounds n) (h : μ.ker ≤ N.action.left.ker)
    (l : List N.G) (hl : listGroup l = μ.ker) (ls : l.length ≤ Fintype.card P ^ 2)
    (aut : GI.Simple.ExceptionalAut.{0} d a) (A : PrincipalAt N μ n r wp cp)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n)) (y : N.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((combinedWork a wp wt).eval (workScale d) n)
      ((combinedCalls cp ct).eval (Scales.mk d).P n) :=
  solve hd hn h l hl ls (screens hd aut A T) y

end GI.Vector.Homogeneous.Terminal.Descent
