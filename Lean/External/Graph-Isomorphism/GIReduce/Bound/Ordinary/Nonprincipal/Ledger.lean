module

public import GIReduce.Bound.Ordinary.Nonprincipal.Table
public import GITheory.Abelian.Preliminary.Ledger

@[expose] public section

/-!
# Charging the preliminary coordinates of a nonprincipal equation

For exact multiplicative accounting use the order of each orbit
summand. For integer budgets assign each scalar its rounded binary
length. This makes every local price admissible and preserves the
dimension sum independently of the chosen simple constituents.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Abelian.Preliminary

variable (O : q.OrbitRows F w)

noncomputable def orbitDimension :=
  Module.finrank (ZMod (B.characteristic U)) ((w.orbitSystem (q.gamma F)).Component O)

noncomputable def orbitWeight := q.orbitDimension F w O * Nat.clog 2 (B.characteristic U)

include hn

theorem orbit_dimension_sum : ∑ O, q.orbitDimension F w O = q.mass :=
  w.orbit_dimensions (q.gamma F) q.leaf.simple hn

theorem orbit_order_prod :
    ∏ O : q.OrbitRows F w, (B.characteristic U) ^ (q.orbitDimension F w O) =
      Nat.card q.leaf.frame.V := by
  rw [Finset.prod_pow_eq_pow_sum,q.orbit_dimension_sum F w hn]
  rw [mass,Large.Leaf.mass,q.leaf.frame.dimension_eq,
    Module.natCard_eq_pow_finrank (K := ZMod (B.characteristic U)),Nat.card_zmod]

theorem orbit_total :
    total (q.orbitWeight F w) = q.mass * Nat.clog 2 (B.characteristic U) :=
  w.orbit_charge (q.gamma F) q.leaf.simple hn _

theorem orbit_uniform (D : q.OrbitRows F w) : Nonempty (q.OrbitK F w O ≃* q.OrbitK F w D) :=
  w.orbitImage_iso (q.gamma F) O q.leaf.simple hn D

theorem orbit_class : GammaHat d (q.OrbitK F w O) :=
  w.orbitGamma_class (q.gamma F) O q.leaf.simple hn

include ha

theorem orbit_weight_pos : 0 < q.orbitWeight F w O :=
  Nat.mul_pos ((degree_pos _).trans_le (q.orbit_degree F w hn ha O))
    (Nat.clog_pos (by decide) (Fact.out (p := (B.characteristic U).Prime)).one_lt)

theorem orbit_admissible : Admissible (q.OrbitK F w O) (q.orbitWeight F w O) := by
  obtain ⟨ρ,hρ,hi,_⟩ := q.orbit_faithful F w hn ha O
  apply admissible hρ hi
  rw [Module.natCard_eq_pow_finrank (K := ZMod (B.characteristic U)),Nat.card_zmod,
    orbitWeight,Nat.mul_comm,pow_mul]
  exact (Nat.pow_le_pow_right (Fact.out (p := (B.characteristic U).Prime)).pos
    (q.orbit_degree F w hn ha O)).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)

theorem orbit_nontrivial : 1 < Nat.card (q.OrbitK F w O) :=
  w.orbitImage_nontrivial (q.gamma F) O q.leaf.simple hn (q.orbit_core F w hn ha)

theorem orbit_positions (hu : U.group ≤ F.kernel) :
    w.positionCount (q.gamma F) O ≤ F.maxLog := by
  rw [w.positionCount_eq]
  exact (w.orbitImage_positions (q.gamma F) O q.leaf.simple hn (q.orbit_core F w hn ha)).trans
    ((Nat.log_le_clog _ _).trans (q.orbit_log F w hn ha O hu))

end GI.Faithful.Ordinary.Elementary.Task
