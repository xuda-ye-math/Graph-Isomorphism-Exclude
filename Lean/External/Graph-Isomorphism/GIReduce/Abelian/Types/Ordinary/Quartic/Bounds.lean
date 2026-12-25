module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Profile

@[expose] public section

/-!
# Uniform prices for the two homogeneous input covers

Let m bound the equation frame measure. Its elementary problem has
measure at most m to the thirteenth power. Cubing this last bound
also covers the coordinates of the regular operator algebra.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open scoped IsMulCommutative

variable {p d n t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (a : Labels N s)

variable [DecidableEq P] {m : ℕ}

theorem comparison_point_count : (frame N s hs hn a).points = N.points := rfl

theorem comparison_size (h : N.Bounds n) (hm : n ≤ m) :
    (frame N s hs hn a).Bounds m := by
  have hdg := h.degree.trans (Nat.pow_le_pow_left hm 6)
  have hw := (narrow N s hs hn a).le.trans (h.width.trans (Nat.pow_le_pow_left hm 6))
  have hg : (frame N s hs hn a).gens.length ≤ m^12 := by
    simp only [frame]
    exact (short N s hs hn a).trans
      ((Nat.pow_le_pow_left hdg 2).trans_eq (pow_mul _ 6 2).symm)
  have hp : (frame N s hs hn a).points.length ≤ m^6 := by
    rw [comparison_point_count]
    exact h.points.trans (Nat.pow_le_pow_left hm 6)
  exact ⟨h.large.trans hm,h.characteristic,hdg,hw,hp,hg⟩

end GI.Vector.Affine.Frame.Types

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

variable (a : q.Label F) {m : ℕ} (hm : j.measure ≤ m)

include hm in
theorem child_scale : (j.single hd).measure ≤ m^39 :=
  (j.single_size hd).trans ((Nat.pow_le_pow_left hm _).trans
    (Nat.pow_le_pow_right ((Nat.zero_lt_succ 15).trans_le (j.min_measure.trans hm)) (by decide)))

include hm in
theorem comparison_bounds : (q.comparisonFrame F a).Bounds (m^39) :=
  comparison_size q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive a
    q.leaf.size (child_scale (hd := hd) hm)

include hm in
theorem kernel_bounds : (q.probeFrame F a).Bounds (m^39) := by
  let n := (j.single hd).measure
  have h := q.leaf.size
  have hn := child_scale (hd := hd) hm
  refine ⟨h.large.trans hn,h.characteristic,h.degree.trans (Nat.pow_le_pow_left hn _),?_,
    h.points.trans (Nat.pow_le_pow_left hn _),?_⟩
  · apply (regular_width q.leaf.frame (q.gamma F) a).trans
    have h₂ : 2 ≤ n := (by decide : 2 ≤ 16).trans h.large
    have hx : q.leaf.frame.width^2 ≤ n^12 :=
      (Nat.pow_le_pow_left h.width 2).trans_eq (pow_mul _ 6 2).symm
    have hm₁ : n^3 ≤ m^39 :=
      (Nat.pow_le_pow_left ((j.single_size hd).trans (Nat.pow_le_pow_left hm 13)) 3).trans_eq
        (pow_mul _ 13 3).symm
    apply le_trans _ (Nat.pow_le_pow_left hm₁ _)
    rw [← pow_mul]
    exact Tables.Size.up h₂ (Tables.Size.plus h₂ hx (Tables.Size.one
      ((by decide : 1 ≤ 2).trans h₂))) (by decide)
  rw [probeFrame,regular_length]
  exact (q.gamma_length F).trans (Nat.pow_le_pow_left hn _)

include hm in
theorem comparison_roots_bound :
    (q.comparisonInput F hu ha he a).roots.length ≤ (m^39)^12 :=
  (q.comparison_roots F hu ha he a).trans
    (Nat.pow_le_pow_left (child_scale (hd := hd) hm) _)

include hm in
theorem kernel_roots_bound : (q.kernelInput F hu ha a).roots.length ≤ (m^39)^12 :=
  (q.kernel_roots F hu ha a).trans
    (Nat.pow_le_pow_left (child_scale (hd := hd) hm) _)

end GI.Faithful.Ordinary.Elementary.Task
