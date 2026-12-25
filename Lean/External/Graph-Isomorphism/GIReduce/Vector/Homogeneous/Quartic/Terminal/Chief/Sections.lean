module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Family

@[expose] public section

/-!
# Recovering a label action from complementary projectors

A family separates the ambient vectors. Split all its projections at once,
so that the section of one label vanishes at every other label. The
ambient endomorphisms then transform by conjugation. Their matrices can
identify the new label without bases on any of the individual summands.
-/

noncomputable section

namespace GI.Vector.Coordinates.Family

open Module GI.FiniteAlgebra

variable {F G U : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} (A : Family ρ)

structure Sections where
  inc : ∀ i, A.W i →ₗ[F] U
  same : ∀ i w, A.q i (inc i w) = w
  other : ∀ i j, j ≠ i → ∀ w, A.q j (inc i w) = 0

namespace Sections

variable {A} (S : A.Sections)

def block (i : A.I) : End F U := (S.inc i).comp (A.q i)

theorem read (i : A.I) (v : U) : A.q i (S.block i v) = A.q i v :=
  S.same _ _

theorem zero (i j : A.I) (hne : j ≠ i) (v : U) : A.q j (S.block i v) = 0 :=
  S.other i j hne _

theorem same_value (i : A.I) (v w : U) :
    S.block i v = S.block i w ↔ A.q i v = A.q i w :=
  ⟨fun h => (S.read i v).symm.trans ((congrArg (A.q i) h).trans (S.read i w)),
    fun h => congrArg (S.inc i) h⟩

theorem idem (i : A.I) : S.block i * S.block i = S.block i :=
  LinearMap.ext fun v => congrArg (S.inc i) (S.read i v)

theorem orthogonal (i j : A.I) (h : j ≠ i) : S.block j * S.block i = 0 :=
  LinearMap.ext fun v => (congrArg (S.inc j) (S.zero i j h v)).trans (map_zero _)

theorem moves (i : A.I) (g : G) (v : U) :
    ρ.act g (S.block i v) = S.block (A.labels.act i g) (ρ.act g v) := by
  apply A.joint
  funext j
  by_cases h : j = A.labels.act i g
  · subst j
    exact (A.equal (g := g) rfl (S.read i v)).trans (S.read _ _).symm
  · have hj : A.labels.act j g⁻¹ ≠ i :=
      fun e => h ((A.labels.act_eq_iff _ _ _).mpr e).symm
    have hx := A.carry _ g _ (S.zero i _ hj v)
    rw [A.labels.inv_act] at hx
    exact hx.trans (S.zero _ _ h _).symm

theorem distinct (hn : ∀ i, Nontrivial (A.W i)) : Function.Injective S.block := by
  intro i j h
  by_contra ne
  obtain ⟨w,hw⟩ := exists_ne (0 : A.W i)
  obtain ⟨v,rfl⟩ := A.onto i w
  apply hw
  rw [← S.read i v,h,S.zero j i ne]

theorem move_iff (hn : ∀ i, Nontrivial (A.W i)) (i j : A.I) (g : G) :
    A.labels.act i g = j ↔ ρ.act g * S.block i = S.block j * ρ.act g := by
  constructor
  · rintro rfl
    exact LinearMap.ext (S.moves i g)
  · intro h
    apply S.distinct hn
    ext v
    have t := (S.moves i g (ρ.act g⁻¹ v)).symm.trans
      (LinearMap.congr_fun h (ρ.act g⁻¹ v))
    change S.block _ _ = S.block j (ρ.act g (ρ.act g⁻¹ v)) at t
    rwa [← ρ.act_mul,inv_mul_cancel,ρ.act_one] at t

end Sections
end GI.Vector.Coordinates.Family
