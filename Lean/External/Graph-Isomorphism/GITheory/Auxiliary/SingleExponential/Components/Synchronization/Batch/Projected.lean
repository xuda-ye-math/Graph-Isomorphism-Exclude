module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Batch.Tensor
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Def

@[expose] public section

/-!
# The projected algebras of an arrow system

At an arrow index the homogeneous comparison at the identity projects to an
algebra of center maps. It contains the units of the leaf kernel below the
index, and the reference witness of a movement conjugates the projected algebra
of the destination onto that of the source. With the reference witnesses of the
leaves these algebras therefore form a leaf family on the arrow indices, whose
source and target cosets contain those of the leaf below.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Central GI.Auxiliary.SingleExponential.Components
open GI.Position.Batches Batch Matrix MulOpposite Module
open scoped Kronecker

section Transport

variable {F : Type*} [Field F] {G I Z : Type*} [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] {M : Motion F ρ C}
    {σ : RightAction G Z} {c : Z → I} (D : Leaves M σ c)

theorem product_transport (z : Z) (g h : G) (z' : Z) (hz : z' = σ.act z g) {k : I}
    (p : ρ.act (c z) g = c z') (q : ρ.act (c z') h = k) :
    (M.mul p q (D.U z g) (D.U z' h) * (D.U z (g * h))⁻¹).val ∈ D.K z := by
  subst hz
  rw [M.mul_end p q (D.step _ h)]
  exact D.product z g h

theorem target_transport (z : Z) (g : G) (a : (C (c z))ˣ) (z' : Z) (hz : z' = σ.act z g)
    (p : ρ.act (c z) g = c z') :
    M.mul p (ρ.act_one _) a (D.V z') = M.mul (D.step z g) (ρ.act_one _) a (D.V (σ.act z g)) := by
  subst hz
  rfl

end Transport

namespace ArrowSystem

variable {F G I Z : Type} [Field F] [Group G] [Finite F] {B : CenterData F G I}
    {σ : RightAction G Z} {c : Z → I} {L : LinearLeaves B σ c} [DecidableEq Z]
    (S : ArrowSystem B L)

include S in
theorem step {o o' : S.O} {g : G} (e : S.pres.ρ.act o g = o') :
    B.ρ.act (c (S.child o)) g = c (S.child o') := by
  rw [← e, S.child_equiv, L.leaves.equivariance]

/-- Source necessity with an arbitrary name of the destination index. -/
theorem source_to {o o' : S.O} {g : G} (e : S.pres.ρ.act o g = o')
    {u : (B.CornerRing (c (S.child o)))ˣ} (hu : u ∈ L.leaves.S (S.child o) g) :
    ∃ A : S.pres.Free o o', Function.Bijective (S.pres.tensor e A) ∧
      ∀ v, S.pres.tensor e A (S.arrow o v) = S.arrow o' (B.eval (S.step e) u v) := by
  subst e
  exact S.source_nec o g u hu

/-- The algebra of center maps that allow a homogeneous comparison of one arrow. -/
def projAlg (o : S.O) : Subalgebra F (B.CornerRing (c (S.child o))) where
  carrier := {x | ∃ A : S.pres.Free o o,
    ∀ v, S.pres.tensor (S.pres.ρ.act_one o) A (S.arrow o v) = S.arrow o (x.unop v)}
  mul_mem' := by
    rintro x y ⟨Ax, hx⟩ ⟨Ay, hy⟩
    refine ⟨Ax * Ay, fun v => ?_⟩
    rw [row_mul, ← hy, ← hx, tensor_one, tensor_one, tensor_one, vecMul_vecMul,
      ← mul_kronecker_mul, mul_one]
  one_mem' := ⟨1, fun v => by
    rw [tensor_one_one]
    rfl⟩
  add_mem' := by
    rintro x y ⟨Ax, hx⟩ ⟨Ay, hy⟩
    refine ⟨Ax + Ay, fun v => ?_⟩
    have h : (x + y).unop v = x.unop v + y.unop v := rfl
    rw [h, map_add, ← hx, ← hy, tensor_one, tensor_one, tensor_one, add_kronecker, vecMul_add]
  zero_mem' := ⟨0, fun v => by
    have h : (0 : B.CornerRing (c (S.child o))).unop v = 0 := rfl
    rw [h, map_zero, tensor_one, zero_kronecker, vecMul_zero]⟩
  algebraMap_mem' r := ⟨algebraMap F (S.pres.K o) r • 1, fun v => by
    have h : (algebraMap F (B.CornerRing (c (S.child o))) r).unop v =
        algebraMap F (B.K (c (S.child o))) r • v := rfl
    rw [h, map_smul, tensor_one, smul_kronecker, one_kronecker_one, vecMul_smul, vecMul_one,
      algebraMap_smul, algebraMap_smul]⟩

theorem mem_projAlg {o : S.O} {x : B.CornerRing (c (S.child o))} :
    x ∈ S.projAlg o ↔ ∃ A : S.pres.Free o o,
      ∀ v, S.pres.tensor (S.pres.ρ.act_one o) A (S.arrow o v) = S.arrow o (x.unop v) :=
  Iff.rfl

theorem projAlg_ne_top (o : S.O) : S.projAlg o ≠ ⊤ := by
  obtain ⟨x, hx⟩ := S.projAlg_proper o
  intro h
  exact hx ((S.mem_projAlg).mp (h ▸ Algebra.mem_top))

/-- The units of the leaf kernel lie in the projected algebra. -/
theorem unit_mem_projAlg (o : S.O) (k : (B.CornerRing (c (S.child o)))ˣ)
    (hk : k.val ∈ L.leaves.K (S.child o)) : k.val ∈ S.projAlg o := by
  have h1 : k * B.motion.unit (c (S.child o)) ∈ L.leaves.S (S.child o) 1 :=
    L.leaves.of_ratio (L.leaves.one (S.child o)) (by rwa [mul_inv_cancel_right])
  obtain ⟨A, -, hA⟩ := S.source_to (S.pres.ρ.act_one o) h1
  refine ⟨A, fun v => ?_⟩
  rw [hA, B.eval_mul_left]
  exact congrArg (S.arrow o) (B.eval_unit _ _)

/-- The scalars of the center field lie in the projected algebra. -/
theorem scalar_mem_projAlg (o : S.O) (k : B.K (c (S.child o))) :
    algebraMap (B.K (c (S.child o))) (B.CornerRing (c (S.child o))) k ∈ S.projAlg o := by
  by_cases hk : k = 0
  · rw [hk, map_zero]
    exact (S.projAlg o).zero_mem
  · let u : (B.CornerRing (c (S.child o)))ˣ :=
      Units.map (algebraMap (B.K (c (S.child o))) (B.CornerRing (c (S.child o)))).toMonoidHom
        (Units.mk0 k hk)
    exact S.unit_mem_projAlg o u
      ((L.sub_eq _ _).mp ((L.sub (S.child o)).algebraMap_mem k))

/-- The reference witness of a movement conjugates the projected algebras. -/
theorem projAlg_normal (o : S.O) (g : G)
    (x : B.CornerRing (c (S.child (S.pres.ρ.act o g)))) :
    x ∈ S.projAlg (S.pres.ρ.act o g) ↔
      (L.leaves.U (S.child o) g).val *
        B.motion.pull (S.step (rfl : S.pres.ρ.act o g = S.pres.ρ.act o g)) x *
          ((L.leaves.U (S.child o) g)⁻¹).val ∈ S.projAlg o := by
  have e : S.pres.ρ.act o g = S.pres.ρ.act o g := rfl
  have e' : S.pres.ρ.act (S.pres.ρ.act o g) g⁻¹ = o := by
    rw [← S.pres.ρ.act_mul, mul_inv_cancel, S.pres.ρ.act_one]
  obtain ⟨Ag, hbij, hAg⟩ := S.source_to e (L.leaves.base (S.child o) g)
  obtain ⟨Ag', hinv⟩ := tensor_inverse S.pres e e' Ag hbij.1
  have hconj := B.eval_conj (S.step e) (L.leaves.U (S.child o) g) x
  constructor
  · rintro ⟨A', hA'⟩
    obtain ⟨c₁, h₁⟩ := tensor_comp S.pres e (S.pres.ρ.act_one (S.pres.ρ.act o g))
    obtain ⟨c₂, h₂⟩ := tensor_comp S.pres (chain e (S.pres.ρ.act_one (S.pres.ρ.act o g))) e'
    have key : ∀ v, S.pres.tensor e' Ag' (S.pres.tensor (S.pres.ρ.act_one _) A'
        (S.pres.tensor e Ag (S.arrow o v))) =
          S.arrow o (((L.leaves.U (S.child o) g).val * B.motion.pull (S.step e) x *
            ((L.leaves.U (S.child o) g)⁻¹).val).unop v) := fun v => by
      rw [hAg, hA', ← hconj, ← hAg, hinv]
    exact ⟨_, fun v => by
      rw [← key, h₁, h₂]
      exact LinearMap.congr_fun (tensor_congr S.pres (by group) _ _ _) _⟩
  · rintro ⟨Ay, hAy⟩
    obtain ⟨c₁, h₁⟩ := tensor_comp S.pres e' (S.pres.ρ.act_one o)
    obtain ⟨c₂, h₂⟩ := tensor_comp S.pres (chain e' (S.pres.ρ.act_one o)) e
    have key : ∀ v, S.pres.tensor e Ag (S.pres.tensor (S.pres.ρ.act_one o) Ay
        (S.pres.tensor e' Ag' (S.arrow (S.pres.ρ.act o g)
          (B.eval (S.step e) (L.leaves.U (S.child o) g) v)))) =
        S.arrow (S.pres.ρ.act o g)
          (x.unop (B.eval (S.step e) (L.leaves.U (S.child o) g) v)) := fun v => by
      rw [← hAg, hinv, hAy, hAg, hconj]
    have key2 : ∃ A'' : S.pres.Free (S.pres.ρ.act o g) (S.pres.ρ.act o g), ∀ v,
        S.pres.tensor (S.pres.ρ.act_one _) A'' (S.arrow (S.pres.ρ.act o g)
          (B.eval (S.step e) (L.leaves.U (S.child o) g) v)) =
        S.arrow (S.pres.ρ.act o g)
          (x.unop (B.eval (S.step e) (L.leaves.U (S.child o) g) v)) :=
      ⟨_, fun v => by
        rw [← key, h₁, h₂]
        exact LinearMap.congr_fun (tensor_congr S.pres (by group) _ _ _) _⟩
    obtain ⟨A'', hA''⟩ := key2
    refine ⟨A'', fun w => ?_⟩
    obtain ⟨v, rfl⟩ := (B.eval (S.step e) (L.leaves.U (S.child o) g)).bijective.2 w
    exact hA'' v

/-- The leaf family on the arrow indices with the projected algebras as kernels. -/
def leaves : Leaves B.motion S.pres.ρ (fun o => c (S.child o)) where
  equivariance o g := by rw [S.child_equiv, L.leaves.equivariance]
  K := S.projAlg
  proper := S.projAlg_ne_top
  U o g := L.leaves.U (S.child o) g
  V o := L.leaves.V (S.child o)
  identity o := S.unit_mem_projAlg o _ (L.leaves.identity (S.child o))
  product o g h := S.unit_mem_projAlg o _
    (product_transport L.leaves (S.child o) g h _ (S.child_equiv o g) _ _)
  normal o g x := S.projAlg_normal o g x

/-- The source cosets of the leaf below are contained in those of the arrow. -/
theorem leaves_S {o : S.O} {g : G} {u : (B.CornerRing (c (S.child o)))ˣ}
    (hu : u ∈ L.leaves.S (S.child o) g) : u ∈ S.leaves.S o g :=
  S.unit_mem_projAlg o _ hu

/-- The target cosets of the leaf below are contained in those of the arrow. -/
theorem leaves_T {o : S.O} {g : G} {u : (B.CornerRing (c (S.child o)))ˣ}
    (hu : u ∈ L.leaves.T (S.child o) g) : u ∈ S.leaves.T o g := by
  obtain ⟨a, ha, rfl⟩ := hu
  exact ⟨a, S.leaves_S ha,
    target_transport L.leaves (S.child o) g a _ (S.child_equiv o g) _⟩

/-- The arrow indices carry a linear leaf system. -/
def linear : LinearLeaves B S.pres.ρ (fun o => c (S.child o)) where
  leaves := S.leaves
  sub o :=
    { (S.projAlg o).toSubsemiring with
      algebraMap_mem' := S.scalar_mem_projAlg o }
  sub_eq _ _ := Iff.rfl
  trans := S.trans

end ArrowSystem

end GI.Auxiliary.SingleExponential.Components.Synchronization
