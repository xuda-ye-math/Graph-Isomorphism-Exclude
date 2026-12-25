module

public import GIReduce.Algebra.Finite.Cost.Bounds.Affine

@[expose] public section

/-!
# The second answer and the affine link

Projection of the quotient answer retains its actual generator-list
length. This pays for the new subgroup of the affine residual. The
coordinate system of that residual fits the square saved in the
subspace input invariant.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h D : ℕ}
    (x : Rows N) (C : N.Cut)

theorem second_short {a b : ℕ}
    (high : ∀ R : C.upper.Section, ∀ y : Rows R.frame, Result y.solutions a b)
    (z : GeneratorCoset N.G) (hz : z.solutions = (x.interior C).solutions)
    (hu : Short P (high (.inside z.generators) ((x.exterior C).restrict z.generators z.rep))) :
    Short P (x.second C high z hz) := by
  let y := (x.exterior C).restrict z.generators z.rep
  let u := high (.inside z.generators) y
  intro v hv
  change Result.shift (listGroup z.generators).subtype z.rep u.answer = some v at hv
  unfold Result.shift at hv
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact (List.length_map ..).le.trans (hu _ hw)

variable [DecidableEq P]

theorem residual_short (hd : N.dimension ≤ D) (v : GeneratorCoset N.G)
    (hv : v.solutions = x.endpoints C) (hs : v.generators.length ≤ Nat.card P * Nat.card P) :
    Short P (x.join C (effective p P) hd v hv) := by
  let y := x.restrict v.generators v.rep
  let B := C.restrict v.generators
  have he := x.locked C v hv
  have hl : (y.space B he).gens.length ≤ Nat.card P * Nat.card P := by
    change (Transport.asMembers _ v.generators rfl).length ≤ _
    simpa only [Transport.asMembers,List.length_map,List.length_attach] using hs
  exact shifted_short (listGroup v.generators).subtype v.rep (affine_short (y.residual B he) hl)

def residualLedger (T : Rates.{u,v} p c) (hd : N.dimension ≤ D) (v : GeneratorCoset N.G)
    (hv : v.solutions = x.endpoints C) (hh : 4*D^2+2 ≤ h)
    (e : Fits c N (h+1)) (a : SmallRows c x)
    (hs : v.generators.length ≤ Nat.card P * Nat.card P) :
    Report T.total (x.join C (effective p P) hd v hv).work h := by
  let y := x.restrict v.generators v.rep
  let B := C.restrict v.generators
  have he := x.locked C v hv
  have hw : (y.space B he).dimension ≤ D^2 :=
    (y.dimension B he).trans (Nat.pow_le_pow_left hd 2)
  have ht : 4*(y.space B he).dimension+2 ≤ h := by omega
  have hf := (e.restrict v.generators hs).space y B he a.square
  exact (affineBy T (y.residual B he) (hf.weaken (Nat.le_succ_of_le ht))).relax ht

end GI.FiniteAlgebra.Dispatch.Cost
