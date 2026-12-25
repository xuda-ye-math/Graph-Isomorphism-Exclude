module

public import GIReduce.Position.Batches.Mixed.Effective
public import GIReduce.Position.Batches.Ordinary.Transport

@[expose] public section

/-!
# Position transport from bases and generators

These bounds count requests on the actual generated input. The
solvable subgroup and the solvable linear service are both internal.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Module BudgetTest Primitive GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {s t ℓ : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

theorem CoverRule.effective (p : CoverRule.{u} G ι P F t)
    (ht : 0 < t) (N : Node.{u} G ι P F t) (hd : N.degree ≤ 2^t) :
    let a := (p.execute (Operations.ofFieldBasis P e) e ht N hd).answer
    answers a = N.solutions ∧ Short a := by
  let z := p.execute (Operations.ofFieldBasis P e) e ht N hd
  exact ⟨z.sound,z.short⟩

theorem effective_letter_transport (N : Node.{u} G ι P F (height s)) (hs : 0 < s) (hd : N.degree ≤ s) :
    let p := (letterRule s : CoverRule.{u} G ι P F (height s))
    let h := hd.trans (height_bound s).le
    let a := (p.execute (Operations.ofFieldBasis P e) e (height_pos _) N h).answer
    answers a = N.solutions ∧ Short a ∧
      p.requests (Operations.ofFieldBasis P e) e (height_pos _) ⟨N,h⟩ ≤ 2^((2*alternatingConstant + 2700)*s*height (height s)) :=
  letter_transport (Operations.ofFieldBasis P e) e N hs hd

theorem effective_local_transport (N : Node.{u} G ι P F (ℓ+height s)) (hl : 0 < ℓ)
    (hd : N.degree ≤ s) (hg : Pick.SimpleBound ℓ (N.A.outer N.η).range) :
    let p := (localRule : CoverRule.{u} G ι P F (ℓ+height s))
    let ht : 0 < ℓ+height s := Nat.add_pos_left hl _
    let h := hd.trans ((height_bound s).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ ℓ)))
    let a := (p.execute (Operations.ofFieldBasis P e) e ht N h).answer
    answers a = N.solutions ∧ Short a ∧
      p.requests (Operations.ofFieldBasis P e) e ht ⟨N,h⟩ ≤ 2^(((2*localScale+245)*4097)*(s+ℓ^3)) :=
  local_transport (Operations.ofFieldBasis P e) e N hl hd hg

end GI.Position.Batches.Mixed

namespace GI.Position.Batches.Ordinary.Letters.Input

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module Mixed Primitive BudgetTest

universe u
variable {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι]
  {A : Letters X ι} (R : Input A) {F : Type*} {V : Type u}
  [Field F] [AddCommGroup V] [Module F V] [DecidableEq F] [Finite F]
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  {n r : ℕ}
  (b : Basis (Fin n) F V) (xs ys : Fin r → List V)
variable {H : Type*} [Group H] (p : A.Product →* H) (a : ProjectiveRight F H V)

theorem effective_transport (hp : Function.Surjective p) :
    let z := R.solve (Operations.ofFieldBasis X e) e b xs ys p a
    answers z = {g | ∀ i, a.subspaces.act (rowSpan F (xs i)) g = rowSpan F (ys i)} ∧
      (∀ w, z = some w → w.generators.length ≤ Fintype.card X * Fintype.card X) ∧
      R.count (Operations.ofFieldBasis X e) e (a.comap p) b xs ys ≤
        2^((2*alternatingConstant + 2700)*size X*height (height (size X))) :=
  R.transport (Operations.ofFieldBasis X e) e b xs ys p a hp

end GI.Position.Batches.Ordinary.Letters.Input
