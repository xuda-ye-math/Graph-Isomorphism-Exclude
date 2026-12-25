module

public import GIReduce.Auxiliary.Residue.Lift
public import GITheory.Auxiliary.Residue.Recenter

@[expose] public section

/-!
# Computing an identity lift and a normalized target
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Family

variable (E : Family F G M)
variable (B : Family F H M) (u : Mˣ)

variable {W : Type*} [Ring W] [Algebra F W] (π : M →ₐ[F] W)

variable [DecidableEq F] {p k n m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (w : Basis (Fin n) F W)
  (a : Basis (Fin m) F E.coeff) (b : Basis (Fin l) F B.coeff)

def origin [Finite M] (h : E.congruent B π u 1) : E.Origin B u π := by
  let s := E.solve B u π 1 d w a b
  have e : s.isSome := (E.solve_iff B u π 1 d w a b).mpr h
  have t := E.solve_some B u π 1 d w a b (Option.some_get e).symm
  exact ⟨_,_,t.1,t.2.1,t.2.2⟩

structure Level (π : M →ₐ[F] W) : Prop where
  normalized : π u.val = 1
  all : ∀ x, E.congruent B π u x

theorem enter [Finite M] [Finite W] (h : ∀ x, E.congruent B π u x) :
    let z := E.origin B u π d w a b (h 1)
    E.Level B z.target π ∧ ∀ g, E.equation B z.target g ↔ E.equation B u g := by
  intro z
  exact ⟨⟨z.normalized,fun g => (z.all_iff π g).mpr (h g)⟩,z.exact_iff⟩

end Family

end GI.Auxiliary.Residue
