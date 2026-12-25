module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.RulePair
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.RuleBasis
public import GIReduce.Auxiliary.SingleExponential.Operators.Bases
public import GIMachine.Auxiliary.SingleExponential.Double.Job

@[expose] public section

/-!
# A unital operator rule on the original ordered labels
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

structure RuleJob where
  p : ℕ
  [prime : Fact p.Prime]
  K : Type
  [field : Field K]
  [extension : Algebra (ZMod p) K]
  k : ℕ
  e : Basis (Fin k) (ZMod p) K
  G : Type
  [group : Group G]
  [decG : DecidableEq G]
  X : Type
  [alphabet : Fintype X]
  [decX : DecidableEq X]
  letters : Tables.Subset.Domain X
  π : G →* Equiv.Perm X
  inj : Function.Injective π
  l : List G
  top : listGroup l = ⊤
  D : Type
  [add : AddCommGroup D]
  [space : Module K D]
  [primeSpace : Module (ZMod p) D]
  [spaceTower : IsScalarTower (ZMod p) K D]
  n : ℕ
  b : Basis (Fin n) (ZMod p) D
  C : Type
  [ring : Ring C]
  [nontrivial : Nontrivial C]
  [alg : Algebra K C]
  [primeAlg : Algebra (ZMod p) C]
  [algTower : IsScalarTower (ZMod p) K C]
  m : ℕ
  c : Basis (Fin m) (ZMod p) C
  P : Rule K G D C C
  t : D
  ht1 : P.left t = 1
  ht2 : P.right t = 1
  ht3 : ∀ g, P.action.act g t = t

namespace RuleJob

attribute [instance] prime field extension group decG alphabet decX add space
  primeSpace spaceTower ring nontrivial alg primeAlg algTower

variable (j : RuleJob)

abbrev V := j.D →ₗ[j.K] j.C
abbrev anchor := j.P.anchor j.t j.ht3
abbrev width := (RuleBasis.native j.e j.b j.c).1
abbrev v := (RuleBasis.native j.e j.b j.c).2
abbrev scalars := RuleBasis.scalars (ZMod j.p) j.K j.D
abbrev fieldMap := (IsScalarTower.toAlgHom (ZMod j.p) j.K j.C).toLinearMap
abbrev action (g : j.G) := op ((j.P.action.act g).restrictScalars (ZMod j.p))

theorem width_eq : j.width = finrank j.K j.D * j.m := by
  let _ := Module.Finite.of_basis j.e
  let _ := Module.Finite.of_basis j.b
  let _ := Module.Finite.of_basis j.c
  let _ := Module.Finite.of_restrictScalars_finite (ZMod j.p) j.K j.D
  let _ := Module.Finite.of_restrictScalars_finite (ZMod j.p) j.K j.C
  have hv : finrank (ZMod j.p) j.V = j.width :=
    (finrank_eq_card_basis j.v).trans (Fintype.card_fin _)
  have hc : finrank (ZMod j.p) j.C = j.m :=
    (finrank_eq_card_basis j.c).trans (Fintype.card_fin _)
  rw [← hv,← hc,← Module.finrank_mul_finrank (ZMod j.p) j.K j.V,
    ← Module.finrank_mul_finrank (ZMod j.p) j.K j.C,Pencil.dimension]
  exact Nat.mul_left_comm _ _ _

theorem pos : 0 < j.width := by
  have h : j.P.left ≠ 0 := fun e => one_ne_zero (j.ht1.symm.trans (LinearMap.congr_fun e j.t))
  let _ : Nontrivial j.V := ⟨_,_,h⟩
  let _ := Module.Finite.of_basis j.v
  have hv : finrank (ZMod j.p) j.V = j.width :=
    (finrank_eq_card_basis j.v).trans (Fintype.card_fin _)
  rw [← hv]
  exact finrank_pos

abbrev opposite := j.c.map (opLinearEquiv (ZMod j.p))

section Build

variable {K G X C V : Type} [Field K] [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    [Ring C] [Algebra K C] [AddCommGroup V] [Module K V]
    (P : Anchor (Coefficients.constant (K := K) (G := G) (C := C)) V)
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
    {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)
    (letters : Tables.Subset.Domain X) (π : G →* Equiv.Perm X) (inj : Function.Injective π)
    (l : List G) (top : listGroup l = ⊤) (x y : V) (pos : 0 < n)

def build : Double.Job where
  p := p
  F := ZMod p
  k := 1
  e := Basis.singleton (Fin 1) (ZMod p)
  G := G
  X := X
  V := V
  A := (actionOver (ZMod p) P.post).range
  B := (actionOver (ZMod p) P.pre).range
  q := {
    letters := letters
    action := π
    faithful := inj
    gens := l
    top := top
    P := P.genuinePair p
    m := (P.rightBasis b c).1
    n := n
    l := (P.flip.rightBasis b (c.map (opLinearEquiv (ZMod p)))).1
    a := (P.rightBasis b c).2
    b := b
    c := (P.flip.rightBasis b (c.map (opLinearEquiv (ZMod p)))).2
    source := x
    target := y }
  positive := pos

end Build

def job := build j.anchor j.v j.c j.letters j.π j.inj j.l j.top j.P.left j.P.right j.pos

theorem job_width : j.job.dimension = j.width := j.job.dimension_eq.trans (Nat.mul_one _)

theorem dimension : j.job.dimension = finrank j.K j.D * j.m := j.job_width.trans j.width_eq

theorem env : j.job.env = j.p := by
  apply Double.Job.effective
  · rw [j.job_width,pow_two,show j.job.k = 1 from rfl,Nat.mul_one]
    exact Rectangle.range_size (actionOver (ZMod j.p) j.anchor.post) j.c j.v
  rw [j.job_width,pow_two,show j.job.k = 1 from rfl,Nat.mul_one]
  exact Rectangle.range_size (actionOver (ZMod j.p) j.anchor.pre) j.opposite j.v

theorem solutions : j.job.q.solutions =
    {g : j.G | ∃ s : j.Cˣ, ∀ x, j.P.left x * s.val = s.val * j.P.right (j.P.action.act g x)} := by
  apply Set.ext
  intro g
  exact (j.anchor.genuine_iff j.p (x := j.P.left) (y := j.P.right) j.ht1 j.ht2 g).trans
    (exists_congr fun s => j.P.anchor_iff j.t j.ht3 g s)

end RuleJob

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
