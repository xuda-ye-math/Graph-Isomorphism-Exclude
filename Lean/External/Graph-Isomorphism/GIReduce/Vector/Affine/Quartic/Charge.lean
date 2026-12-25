module

public import GIReduce.Vector.Affine.Quartic.Restart
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Reached

@[expose] public section

/-!
# Charging the chief search and its single grid

Count every layer inspection, normal growth step and abelian cut, including
the scans that stopped early. The bound is polynomial in the input size.
As in the ordinary affine solver these are structural service counts.
-/

namespace GI.Vector.Affine.Frame.Chief.Descent

open GI.Faithful GI.Tables

variable {p d s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (D : Descent N)

def charge := D.rounds + D.inspections + D.steps + D.refinements

theorem charge_bound (h : N.Bounds s) : D.charge ≤ s ^ 33 := by
  have h₂ := (by decide : 2 ≤ 16).trans h.large
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have hn : Fintype.card P ^ 2 ≤ s ^ 12 :=
    (Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm
  have hs := D.scans.trans h.dimension
  have hr := D.length.trans (Size.mul hs hn)
  have hi := D.checks.le.trans (Size.plus h₂ hr hs)
  have hw := D.work.trans (Size.mul hr (Size.plus h₂ hn h₁))
  have hc := D.cuts.trans (Size.mul hr hn)
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ hr hi) hw) hc

end GI.Vector.Affine.Frame.Chief.Descent

namespace GI.Faithful.Ordinary.TopPrincipal.Quartic

open GI.Bound GI.Tables GI.Vector.Affine.Frame

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {hd : 5 ≤ d}

def setup := (Perfect.raise ⟨0,13⟩ 33).plus (Perfect.raise ⟨1,13⟩ 64)

def work (r : Rates) (u : Monomial) :=
  setup.plus ((multiplicity.product u).plus (Elementary.Available.work r))

theorem setup_bound (hz : N.Bounds (j.single hd).measure) (D : Chief.Descent N) :
    D.charge + D.last.gridCharge (j.single hd).measure ≤
      setup.eval (Scales.mk d).F j.measure := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Perfect.raise_eval,Perfect.raise_eval]
  simp only [Monomial.eval,pow_zero,one_mul,pow_one]
  have he := Nat.mul_le_mul_left (Scales.mk d).F (j.single_size hd)
  exact Nat.add_le_add ((D.charge_bound hz).trans (Nat.pow_le_pow_left (j.single_size hd) _))
    ((D.last.gridCharge_bound hz).trans (Nat.pow_le_pow_left he _))

end GI.Faithful.Ordinary.TopPrincipal.Quartic
