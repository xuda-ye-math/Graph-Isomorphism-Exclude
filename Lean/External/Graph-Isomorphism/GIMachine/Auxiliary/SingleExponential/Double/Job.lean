module

public import GIReduce.Auxiliary.SingleExponential.Field
public import GIMachine.Auxiliary.SingleExponential.Replay.Coset

@[expose] public section

/-!
# Displayed two-correction problems over finite extensions

The initial field is the prime field. Every extension comes with
an ordered basis. Its multiplier remains part of the vector space
dimension during recursion. The actions of both algebras may have
kernels, so excess algebra dimensions are counted separately.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite

structure Job where
  p : ℕ
  [prime : Fact p.Prime]
  F : Type
  [field : Field F]
  [decF : DecidableEq F]
  [extension : Algebra (ZMod p) F]
  k : ℕ
  e : Basis (Fin k) (ZMod p) F
  G : Type
  [group : Group G]
  [decG : DecidableEq G]
  X : Type
  [letters : Fintype X]
  [decX : DecidableEq X]
  V : Type
  [add : AddCommGroup V]
  [space : Module F V]
  A : Type
  [aRing : Ring A]
  [aAlg : Algebra F A]
  [aCoeff : Module Aᵐᵒᵖ V]
  [aTower : IsScalarTower F Aᵐᵒᵖ V]
  B : Type
  [bRing : Ring B]
  [bAlg : Algebra F B]
  [bCoeff : Module Bᵐᵒᵖ V]
  [bTower : IsScalarTower F Bᵐᵒᵖ V]
  q : PairInput F G X V A B
  positive : 0 < q.n

namespace Job

attribute [instance] prime field decF extension group decG letters decX add space
  aRing aAlg aCoeff aTower bRing bAlg bCoeff bTower

variable (j : Job)

instance finiteExtension : Module.Finite (ZMod j.p) j.F := Module.Finite.of_basis j.e

abbrev read := j.q.readField (ZMod j.p) j.positive
abbrev degree := j.read.degree
abbrev dimension := j.read.M

theorem dimension_eq : j.dimension = j.q.n * j.k := by
  change j.q.n * finrank (ZMod j.p) j.F = _
  rw [finrank_eq_card_basis j.e,Fintype.card_fin]

theorem positive_degree : 0 < j.k := by
  have h := j.read.hM
  change 0 < j.dimension at h
  rw [j.dimension_eq] at h
  exact Nat.pos_of_mul_pos_left h

def env := j.p + (j.q.m * j.k - j.dimension^2) + (j.q.l * j.k - j.dimension^2)

theorem effective (ha : j.q.m * j.k ≤ j.dimension^2) (hb : j.q.l * j.k ≤ j.dimension^2) :
    j.env = j.p := by
  simp only [env,Nat.sub_eq_zero_of_le ha,Nat.sub_eq_zero_of_le hb,Nat.add_zero]

/-- The same ordered sublist is used in the matrix table and in the initial frame. -/
def listed : List j.G := compressWith j.read.D.test j.q.gens

theorem sublist : j.listed.Sublist j.q.gens := compressWith_sublist _ _

theorem top : listGroup j.listed = ⊤ :=
  (listGroup_compressWith j.read.D.correct _).trans j.q.top

theorem short : 2 ^ j.listed.length ≤ Nat.card j.G := by
  let : Finite j.read.G := j.read.D.finite
  exact (compressWith_order j.read.D.correct j.q.gens).trans (Subgroup.card_le_card_group _)

theorem length : j.listed.length ≤ j.degree^2 :=
  Adaptive.short_length j.read j.short

end Job

abbrev Procedure := ∀ j : Job, j.q.Reply

end GI.RAM.Auxiliary.SingleExponential.Double
