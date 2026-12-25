module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Bounds
public import GIReduce.Bound.Ordinary.Table.Local.Matching
public import GIReduce.Bound.Ordinary.Elementary.Perfect

@[expose] public section

/-!
# Ordinary request bounds for a single local equation

The entire permutation action of the local image goes into the
auxiliary domain. Thus the top image is trivial. The number of
positions is charged against the local logarithm, separately from
the polynomial bound on the size of the compatible table.
-/

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables GI.Vector.Affine.Job

def size (a : ℕ) : Monomial := ⟨Simple.sparseExponent a 0,13⟩

def extent (a : ℕ) : Monomial := Perfect.raise (size a) 12

def base (r : Rates) (a : ℕ) : Monomial :=
  (Monomial.mk (Simple.sparseExponent a 0) 0).plus (Matching.base r (extent a))

def bits (r : Rates) (a : ℕ) := Matching.bits r (extent a)

structure Support {d : ℕ} (c : Rules) (r : Rates) (a : ℕ) (j : Internal d) : Prop where
  bits : (OrbitSolver.bits r a).eval (Scales.mk d).P j.measure ≤
    c.prices.bits.eval (Scales.mk d).P j.measure
  degree : (OrbitSolver.base r a).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ≤
    c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)

variable {d p a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {F : Frame j}
    {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (Seed.orbitScale d a * (j.single hd).measure))
    (hl : Fintype.card P ≤ F.maxLog * Seed.orbitScale d a)
    (H : Support c r a j)
    {t : Tables.Input N.G} (h : N.SmallTable (Seed.orbitScale d a * (j.single hd).measure) t)

theorem size_bound (a : ℕ) (j : Internal d) (hd : 5 ≤ d) :
    Seed.orbitScale d a * (j.single hd).measure ≤ (size a).eval (Scales.mk d).P j.measure :=
  Nat.mul_le_mul_left _ (j.single_size hd)

include hz h in
theorem measure : t.measure (N.available hg) ≤
    (Matching.packet (extent a)).eval (Scales.mk d).P j.measure := by
  rw [Matching.packet_eval,extent,Perfect.raise_eval]
  exact (h.measure hz hg).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (size_bound a j hd) _) _)

def split : Table.Local.Split (N.available hg) :=
  Table.Local.Split.allLocal _ (N.available hg).action (N.available hg).injective le_rfl

include h hz hl H in
theorem limits : Table.Local.Limits F c r (split hg) t := by
  have hm := measure hg hz h
  have ht : Nat.clog 2 (Nat.card (split hg).top.range) = 0 :=
    Table.Local.Split.allLocal_log _ _ _ _
  refine ⟨?_,ht.le.trans (Nat.zero_le _),?_,fun _ => ht.le.trans (Nat.zero_le _)⟩
  · apply le_trans _ H.bits
    rw [bits,Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  rw [Nat.add_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ H.degree)
  apply le_trans _ (Nat.mul_le_mul_left _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos
    (Frame.log_pos j)))
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · simp only [Monomial.eval,pow_zero,mul_one]
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos F.maxLog))
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
  rw [Monomial.substitute_eval]
  refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
  rw [Matching.logs,Monomial.eval,pow_one]
  exact (Matching.packet (extent a)).log_substitute _ hm

end GI.Faithful.Ordinary.OrbitSolver
