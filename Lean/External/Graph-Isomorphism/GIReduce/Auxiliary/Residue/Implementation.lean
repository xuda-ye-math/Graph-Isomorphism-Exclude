module

public import GIReduce.Auxiliary.Residue.Action

@[expose] public section

/-!
# Testing implementation on a semisimple source

There is no need to list target labels or compute an inverse of the
final injection. Both colors are calculated on the source labels.
A successful return certifies all group elements simultaneously.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {G : Type*} [Group G]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

open GI.Position.Batches GI.FiniteAlgebra.Transport

namespace Rule

variable (P : Rule F G D (End F W) (End F X))

namespace Certificate

variable {P} {n : ℕ} (z : P.Certificate n)

variable [Finite F] [DecidableEq F] {p k s w l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (L : Access G s) (d : Basis (Fin k) (ZMod p) F) (w₁ : Basis (Fin w) F W)
  (w₂ : Basis (Fin l) F X)

def sourceColor (e : Label P.subject) := Color.rank w₁ e.val.val

def targetColor (e : Label P.subject) := Color.rank w₂ (z.finalMap e.val)

omit [Finite F] in
theorem colors (g : G) :
    (∀ e, sourceColor w₁ e = z.targetColor w₂ (z.permutes.move g e)) ↔ z.exactColors g := by
  simp only [sourceColor,targetColor,Color.correct]
  rfl

def basisOf := z.coords.2.map z.identify

variable [Finite W] [Finite X] [Finite P.subject] [IsSemisimpleRing P.subject]

def implement : Test P.spatial s := by
  let v := Center.enumerate d z.basisOf
  have hf : ∀ e : Label P.subject, sourceColor w₁ e < w+1 :=
    fun _ => Nat.lt_succ_of_le (Color.rank_le _ _)
  have he (g : G) : (∀ e, sourceColor w₁ e = z.targetColor w₂ (z.permutes.move g e)) ↔
      P.spatial g := (z.colors w₁ w₂ g).trans (z.test_iff g)
  exact match Color.compare v L d z.basisOf z.permutes _ (z.targetColor w₂) hf with
  | .full h => .full (fun g => (he g).mp (h g))
  | .proper y => .proper (y.weaken fun g => (he g).mpr)

end Certificate

variable [Finite F] [DecidableEq F] {p k s w l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (L : Access G s) (d : Basis (Fin k) (ZMod p) F) (w₁ : Basis (Fin w) F W)
  (w₂ : Basis (Fin l) F X)
variable {m n t : ℕ} (a : Basis (Fin n) F (End F W)) (b : Basis (Fin m) F (End F X))
  (c : Basis (Fin t) F D)

def testImplementation [Finite W] [Finite X] [Finite P.subject] [IsSemisimpleRing P.subject]
    (hu : P.Unital) : Test P.spatial s :=
  match P.certify L d a b c hu with
  | .inl z => .proper (z.weaken fun _ hg => hg.coherent)
  | .inr z => z.implement L d w₁ w₂

end Rule

end GI.Auxiliary.Residue
