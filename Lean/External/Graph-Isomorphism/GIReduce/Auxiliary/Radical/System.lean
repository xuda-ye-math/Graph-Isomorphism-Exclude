module

public import GITheory.Auxiliary.Radical.System
public import GIReduce.Auxiliary.Radical.Remove
public import GIReduce.Auxiliary.Residue.Origin

@[expose] public section

/-!
# Computing a family of matched lifts from one universal level

Choose the two units by the fixed-label diagonal test with target one.
The source lift does not depend on the target of the new affine equation.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G H : Type*} [Group G] [Group H] (L : Layer F M)

open GI.Position.Batches

namespace System

variable {L} (S : L.System G H)

variable [Finite M] [DecidableEq F] {p k n m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F M)
    (x : Basis (Fin m) F S.left.coeff) (y : Basis (Fin l) F S.right.coeff)

def currentBasis : IndexedBasis F (M ⧸ L.I) :=
  Computed.basis b _ (Lists.power_span b d L.index)

omit [Finite M] in
theorem current_size : (currentBasis (L := L) d b).1 ≤ n :=
  Computed.limit b _ (Lists.power_span b d _)

variable (t : L.Target) (h : ∀ a, S.left.congruent S.right L.before t.u a)

omit [Finite M] [DecidableEq F] in
include h in
theorem identity (i : G × H) : S.left.congruent S.right L.before 1 i := by
  obtain ⟨z,v,hz,hv,he⟩ := h i
  rw [Units.val_mul,map_mul,t.normalized,mul_one] at he
  exact ⟨z,v,hz,hv,by rwa [mul_one]⟩

def choose (i : G × H) : {g // S.valid i g} := by
  let w := (currentBasis (L := L) d b).2
  let r := S.left.solve S.right 1 L.before i d w x y
  have ht : r.isSome := (S.left.solve_iff S.right 1 L.before i d w x y).mpr (S.identity t h i)
  have he := S.left.solve_some S.right 1 L.before i d w x y (Option.some_get ht).symm
  let v := r.get ht
  have hh : L.before v.1.val = L.before v.2.val :=
    he.2.2.trans (congrArg (fun z : Mˣ => L.before z.val) (mul_one v.2))
  exact ⟨S.make v.1 v.2 he.1 he.2.1 hh,he.1,he.2.1⟩

def start := S.lifts (S.choose d b x y t h)

theorem step (a : G × H) :
    S.left.congruent S.right L.after t.u a ↔ (S.start d b x y t h).exact t a :=
  S.after_iff t _ a

end System

end Layer

end GI.Auxiliary.Radical
