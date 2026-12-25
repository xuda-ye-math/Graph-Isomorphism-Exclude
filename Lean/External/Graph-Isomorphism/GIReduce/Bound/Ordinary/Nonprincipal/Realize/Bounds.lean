module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Frame

@[expose] public section

/-!
# Width, simplicity and nonprincipality after descent

The quotient coordinates keep the parent width. Only the permutation
degree acquires a parameter factor, and the orbit length is accounted
for separately. A principal equation on the image would restrict to a
principal equation on the term of the original perfect system.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Simple

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

theorem orbitJob_nonprincipal (D : w.Orbit s) :
    ¬ Principal (w.orbitFrame s O hs hn).action (w.orbitJob s O hs hn D).f := by
  rintro ⟨v,hv⟩
  apply (w.orbitSystem s).local_nonprincipal O hs x.cocycle (noFixed hs w.active) hn
    w.silent (w.orbitLift_perfect s O)
  refine ⟨v,fun g _ => ?_⟩
  have ht := hv (w.orbitProject s O g)
  rwa [w.orbitFrame_action,w.orbitJob_formula] at ht

theorem orbitFrame_faithful : Function.Injective (w.orbitFrame s O hs hn).action.left := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨g,rfl⟩ := w.orbitProject_onto s O a
  have hf := ((w.orbitFrame s O hs hn).action.left_eq_one _).mp ha
  rw [w.orbitFrame_action] at hf
  exact Subtype.ext (MonoidHom.mem_ker.mp ((w.orbitPerm_linear s O hs hn).ge
    ((((w.orbitSystem s).localLinear O).left_eq_one g).mpr hf)))

theorem orbitFrame_dimension :
    (w.orbitFrame s O hs hn).dimension = Module.finrank (ZMod p) ((w.orbitSystem s).piece O) :=
  (w.orbitFrame s O hs hn).dimension_eq.trans (w.orbit_dimension s O hs hn)

theorem orbitFrame_positive : 0 < (w.orbitFrame s O hs hn).dimension := by
  rw [w.orbitFrame_dimension,Module.finrank_pos_iff]
  exact Submodule.nontrivial_iff_ne_bot.mpr
    ((w.orbitSystem s).nonzero hs x.cocycle (noFixed hs w.active) hn O)

theorem orbitFrame_width : (w.orbitFrame s O hs hn).width = N.width := by
  change max (w.orbitCoords s O).gens.length (w.orbitCoords s O).tests.length = _
  rw [(w.orbit_lengths s O).1,(w.orbit_lengths s O).2]
  rfl

def orbitScale (d a : ℕ) := (Scales.mk d).P ^ sparseExponent a 0

theorem orbitScale_pos (d a : ℕ) : 0 < orbitScale d a :=
  Nat.pow_pos (Scales.mk d).P_pos

variable {a m n : ℕ} (h : ExceptionalOrder.{0} d a)

theorem orbitDegree (h : ExceptionalOrder.{0} d a) (hm : w.positionCount s O ≤ m) :
    Fintype.card (Fin (w.orbitWidth s O)) ≤ m * orbitScale d a := by
  rw [Fintype.card_fin,orbitWidth]
  exact Nat.mul_le_mul hm (w.orbitSize_bound s O h)

include hs hn h in
theorem orbitDegree_size (hz : N.Bounds n) :
    Fintype.card (Fin (w.orbitWidth s O)) ≤ (orbitScale d a * n)^6 := by
  have hl := (w.positionCount_le s O).trans ((w.row_bound hs hn).trans hz.dimension)
  rw [mul_pow,Nat.mul_comm]
  exact (w.orbitDegree s O h hl).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))

include h in
theorem orbitFrame_bounds (hz : N.Bounds n) :
    (w.orbitFrame s O hs hn).Bounds (orbitScale d a * n) := by
  have hl : n ≤ orbitScale d a * n := Nat.le_mul_of_pos_left _ (orbitScale_pos d a)
  have hd := w.orbitDegree_size s O hs hn h hz
  refine ⟨hz.large.trans hl,hz.characteristic,hd,?_,?_,?_⟩
  · rw [w.orbitFrame_width]
    exact hz.width.trans (Nat.pow_le_pow_left hl _)
  · change (List.finRange (w.orbitWidth s O)).length ≤ _
    rw [List.length_finRange]
    rwa [Fintype.card_fin] at hd
  · dsimp only [orbitFrame]
    rw [Fintype.card_fin] at hd
    exact (w.orbitNumbered_short s O).trans
      ((Nat.pow_le_pow_left hd 2).trans_eq (pow_mul _ 6 2).symm)

end GI.Vector.Affine.Job.Seed
