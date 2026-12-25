module

public import GIReduce.Algebra.Finite.Cost.Assembly.Outputs

@[expose] public section

/-!
# Compression input size at scalar terminals
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Assembly

open Transport
open scoped IsMulCommutative

theorem Sized.weaken {G : Type*} {k l : ℕ} {z : Option (GeneratorCoset G)}
    (h : Sized k z) (hl : k ≤ l) : Sized l z :=
  fun b hb => (h b hb).trans hl

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ} (e : Fits c N h)
    (hs : N.action.Scalar)

include e in
theorem power_size [DecidableEq N.action.operators] [N.action.Scalar]
    (y : N.action.operatorsˣ) (m : ℕ) :
    Sized c.g (N.action.pullPower N.π N.points N.gens y m) :=
  fun _ hz => (multiplicative_length _ _ _ _ N.faithful N.full hz).trans e.degree

include e in
theorem vector_size [DecidableEq N.V] [DecidableEq N.action.operators] [N.action.Scalar]
    (v w : N.V) :
    Sized c.g (N.action.pullVector N.π N.points N.gens N.coords (data N) v w) := by
  rw [LinearRight.pullVector]
  split
  · split
    · intro z hz
      cases hz
      exact e.count
    · intro _ hz; contradiction
  · dsimp only
    split
    · intro _ hz; contradiction
    · exact power_size e _ _

include e in
theorem affine_size (x : Affine N) :
    Sized (maxSize p (Fintype.card P) c.b c.g) (x.scalar hs).answer := by
  let _ := N.coords.decEq
  let _ := (data N).decEq
  have hb := (le_max_right _ _).trans e.width
  let ds := NormalList.derived N.π N.points N.gens 1
  have hd : listGroup ds = commutator N.G :=
    (NormalList.derived_correct _ _ _ N.faithful N.full N.generated 1).trans (Subgroup.derivedSeries_one _)
  change Sized _ (N.action.fromDerived N.π N.points N.gens N.generated N.coords
    x.f ds hd x.target)
  rw [LinearRight.fromDerived]
  split
  · dsimp only
    rw [LinearRight.principal]
    split
    · exact (additive_length N.π N.points N.faithful N.full N.coords N.gens x.f x.target
        e.points e.count hb).weaken (Nat.le_add_left _ _)
    · exact (vector_size e _ _).weaken (Nat.le_add_right _ _)
  · have hl := (NormalList.derived_length N.π N.points N.gens N.faithful N.full 1).trans e.degree
    exact full_length _ _ N.faithful N.full N.coords N.gens x.f _ _ hd e.points e.count hb hl

include e in
theorem rows_size (x : Rows N) {a : ℕ} :
    Sized c.g (x.scalar (a := a) hs).answer := by
  let _ := (data N).decEq
  change Sized _ (N.action.scalarRows N.π N.points N.gens N.coords (data N) x.rs x.ts p)
  rw [LinearRight.scalarRows]
  split
  · split
    · intro _ hz; contradiction
    · exact power_size e _ _
  · intro _ hz; contradiction

end GI.FiniteAlgebra.Dispatch.Cost.Assembly
