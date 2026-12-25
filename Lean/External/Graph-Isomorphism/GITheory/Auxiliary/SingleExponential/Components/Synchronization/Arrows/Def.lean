module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Centers

@[expose] public section

/-!
# Linear leaf systems and unified arrow systems
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Central
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.Projection
open GI.FiniteAlgebra GI.Position.Batches Module Matrix MulOpposite
open scoped Kronecker

/-! ## Section 3: Linear leaf systems and unified arrow systems -/

section ArrowDef

variable {F G I Z : Type} [Field F] [Group G] [Finite F]

/-- A transitive `Leaves` family whose leaf kernels `D.K z` are `K_{c z}`-subalgebras
of `RowEnd (B.K (c z)) (B.P (c z))` (as produced by `Subfields.Linear.enlargeDemand`). -/
structure LinearLeaves (B : CenterData F G I) (σ : RightAction G Z) (c : Z → I) where
  leaves : Leaves B.motion σ c
  sub : ∀ z, Subalgebra (B.K (c z)) (B.CornerRing (c z))
  sub_eq : ∀ z x, x ∈ sub z ↔ x ∈ leaves.K z
  trans : ∀ z w, ∃ g, σ.act z g = w

namespace LinearLeaves

variable {B : CenterData F G I} {σ : RightAction G Z} {c : Z → I}
    (L : LinearLeaves B σ c)

theorem sub_proper (z : Z) : L.sub z ≠ ⊤ := by
  intro h
  apply L.leaves.proper z
  ext x
  simp [← L.sub_eq z x, h]

theorem mem_sub_iff (z : Z) (x : B.CornerRing (c z)) :
    x ∈ L.sub z ↔ x ∈ L.leaves.K z :=
  L.sub_eq z x

/-- `F`-algebra structure on each `L.sub z` via `F → B.K (c z) → L.sub z`. -/
@[instance_reducible]
def subAlgebraF (z : Z) : Algebra F (L.sub z) :=
  Algebra.compHom (L.sub z) (algebraMap F (B.K (c z)))

/-- Transport of `L.sub` along a group step, as a ring equivalence. -/
def subStepEquiv (z : Z) (g : G) : L.sub (σ.act z g) ≃+* L.sub z where
  toFun x := ⟨stepEquiv L.leaves z g x.val, (L.mem_sub_iff z _).mpr
    ((L.leaves.normal z g x.val).mp ((L.mem_sub_iff _ _).mp x.property))⟩
  invFun y := ⟨(stepEquiv L.leaves z g).symm y.val, (L.mem_sub_iff _ _).mpr
    ((L.leaves.normal z g _).mpr (by
      change stepEquiv L.leaves z g ((stepEquiv L.leaves z g).symm y.val) ∈ L.leaves.K z
      rw [(stepEquiv L.leaves z g).apply_symm_apply]
      exact (L.mem_sub_iff z _).mp y.property))⟩
  left_inv x := Subtype.ext ((stepEquiv L.leaves z g).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((stepEquiv L.leaves z g).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul (stepEquiv L.leaves z g) x.val y.val)
  map_add' x y := Subtype.ext (map_add (stepEquiv L.leaves z g) x.val y.val)

theorem sub_equiv_of_trans (z w : Z) : Nonempty (L.sub z ≃+* L.sub w) := by
  obtain ⟨g, rfl⟩ := L.trans z w
  exact ⟨(L.subStepEquiv z g).symm⟩

end LinearLeaves

/-- A unified transitive arrow system outputting a `Central.Prescription` (PP 6·11
`def::arrows` and `lem::convert`). -/
structure ArrowSystem (B : CenterData F G I) {σ : RightAction G Z} {c : Z → I}
    (L : LinearLeaves B σ c) [DecidableEq Z] where
  O : Type
  [finO : Fintype O]
  pres : Central.Prescription F G O
  trans : ∀ o₁ o₂, ∃ g, pres.ρ.act o₁ g = o₂
  child : O → Z
  child_equiv : ∀ o g, child (pres.ρ.act o g) = σ.act (child o) g
  child_surj : Function.Surjective child
  [extAlg : ∀ o, Algebra (B.K (c (child o))) (pres.K o)]
  [extTower : ∀ o, IsScalarTower F (B.K (c (child o))) (pres.K o)]
  ext_σ : ∀ {o₁ o₂ g} (e : pres.ρ.act o₁ g = o₂) (r : B.K (c (child o₁))),
    pres.σ e (algebraMap (B.K (c (child o₁))) (pres.K o₁) r) =
      algebraMap (B.K (c (child o₂))) (pres.K o₂)
        (B.γ (show B.ρ.act (c (child o₁)) g = c (child o₂) by
          rw [← e, child_equiv, L.leaves.equivariance]) r)
  arrow : ∀ o, B.P (c (child o)) →ₗ[B.K (c (child o))] pres.Block o
  source_nec : ∀ (o : O) (g : G) (u : (B.CornerRing (c (child o)))ˣ),
    u ∈ L.leaves.S (child o) g →
    ∃ A : pres.Free o (pres.ρ.act o g),
      Function.Bijective (pres.tensor (rfl : pres.ρ.act o g = pres.ρ.act o g) A) ∧
      ∀ v, pres.tensor (rfl : pres.ρ.act o g = pres.ρ.act o g) A (arrow o v) =
        arrow (pres.ρ.act o g)
          (B.eval (show B.ρ.act (c (child o)) g = c (child (pres.ρ.act o g)) by
            rw [child_equiv, L.leaves.equivariance]) u v)
  projAlg_proper : ∀ o : O,
    ∃ S : B.CornerRing (c (child o)),
      ¬ ∃ A : pres.Free o o,
        ∀ v, pres.tensor (pres.ρ.act_one o) A (arrow o v) = arrow o (S.unop v)
  dim_bound : ∀ z : Z,
    (∑ o ∈ Finset.univ.filter (fun o => child o = z),
      finrank (B.K (c (child o))) (pres.Block o)) ≤ finrank (B.K (c z)) (B.P (c z))

attribute [instance] ArrowSystem.finO ArrowSystem.extAlg ArrowSystem.extTower

namespace ArrowSystem

variable {B : CenterData F G I} {σ : RightAction G Z} {c : Z → I}
    {L : LinearLeaves B σ c} [DecidableEq Z] (A : ArrowSystem B L)

/-- The target arrow `N'_o = V_{child o}⁻¹ ∘ N_o` (in row-action order: first apply the
inverse of the `K`-linear identity witness `V_{child o}`, then `N_o`). -/
def targetArrow (o : A.O) : B.P (c (A.child o)) →ₗ[B.K (c (A.child o))] A.pres.Block o :=
  (A.arrow o).comp (B.evalOne (c (A.child o)) (L.leaves.V (A.child o))).symm.toLinearMap

/-- Target necessity follows automatically from `source_nec` by cancellation of `V_{z^g}`. -/
theorem target_nec (o : A.O) (g : G) (u : (B.CornerRing (c (A.child o)))ˣ)
    (hu : u ∈ L.leaves.T (A.child o) g) :
    ∃ M : A.pres.Free o (A.pres.ρ.act o g),
      Function.Bijective (A.pres.tensor (rfl : A.pres.ρ.act o g = A.pres.ρ.act o g) M) ∧
      ∀ v, A.pres.tensor (rfl : A.pres.ρ.act o g = A.pres.ρ.act o g) M (A.arrow o v) =
        A.targetArrow (A.pres.ρ.act o g)
          (B.eval (show B.ρ.act (c (A.child o)) g = c (A.child (A.pres.ρ.act o g)) by
            rw [A.child_equiv, L.leaves.equivariance]) u v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨M, hbij, hM⟩ := A.source_nec o g a ha
  refine ⟨M, hbij, fun v => ?_⟩
  rw [hM v]
  have heval : ∀ (z' : Z) (ez : z' = σ.act (A.child o) g) (w : B.P (c (A.child o))),
      (B.evalOne (c z') (L.leaves.V z')).symm
        (B.eval (show B.ρ.act (c (A.child o)) g = c z' by rw [ez, L.leaves.equivariance])
          (B.motion.mul (L.leaves.step (A.child o) g) (B.ρ.act_one _) a
            (L.leaves.V (σ.act (A.child o) g))) w) =
      B.eval (show B.ρ.act (c (A.child o)) g = c z' by rw [ez, L.leaves.equivariance]) a w := by
    rintro _ rfl w
    have h1 := B.eval_mul (L.leaves.step (A.child o) g) (B.ρ.act_one (c (σ.act (A.child o) g)))
      a (L.leaves.V (σ.act (A.child o) g)) w
    have h2 : B.eval (show B.ρ.act (c (A.child o)) g = c (σ.act (A.child o) g) from
          L.leaves.step (A.child o) g)
        (B.motion.mul (L.leaves.step (A.child o) g) (B.ρ.act_one _) a
          (L.leaves.V (σ.act (A.child o) g))) w =
        B.evalOne (c (σ.act (A.child o) g)) (L.leaves.V (σ.act (A.child o) g))
          (B.eval (L.leaves.step (A.child o) g) a w) := by
      have hg : g * 1 = g := mul_one g
      have hcast : ∀ {g' : G} (hg' : g' = g) (e : B.ρ.act (c (A.child o)) g' = c (σ.act (A.child o) g)),
          B.eval e (B.motion.mul (L.leaves.step (A.child o) g) (B.ρ.act_one _) a
            (L.leaves.V (σ.act (A.child o) g))) w =
          B.eval (L.leaves.step (A.child o) g)
            (B.motion.mul (L.leaves.step (A.child o) g) (B.ρ.act_one _) a
              (L.leaves.V (σ.act (A.child o) g))) w := by
        rintro _ rfl _
        rfl
      rw [← hcast hg (chain (L.leaves.step (A.child o) g) (B.ρ.act_one _))]
      exact h1
    rw [h2]
    exact (B.evalOne (c (σ.act (A.child o) g)) (L.leaves.V (σ.act (A.child o) g))).symm_apply_apply _
  change A.arrow (A.pres.ρ.act o g) _ =
    A.arrow (A.pres.ρ.act o g) ((B.evalOne (c (A.child (A.pres.ρ.act o g)))
      (L.leaves.V (A.child (A.pres.ρ.act o g)))).symm _)
  rw [heval (A.child (A.pres.ρ.act o g)) (A.child_equiv o g) v]

end ArrowSystem

end ArrowDef

end GI.Auxiliary.SingleExponential.Components.Synchronization
