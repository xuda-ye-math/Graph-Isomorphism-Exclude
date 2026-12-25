module

public import GIReduce.Auxiliary.Residue.Transfer

@[expose] public section

/-!
# Bases for both commutants in the parameter space

Commuting with the right multipliers of a coefficient basis is equivalent
to commuting with the entire coefficient algebra. The computed dimension
of the two-summand parameter space is at most twice the squared dimension
of the quotient.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Commutant

variable {C : Subalgebra F M} {n m : ℕ} (w : Basis (Fin n) F M) (a : Basis (Fin m) F C)

def matrices (i : Fin m) := LinearMap.mulRight F (a i).val

theorem reduced :
    Subalgebra.centralizer F (Set.range (matrices a)) = algebra C := by
  ext t
  rw [Subalgebra.mem_centralizer_iff,criterion]
  constructor
  · intro h x y hy
    let u := (LinearMap.mulLeft F x).comp C.val.toLinearMap
    let v := (LinearMap.mulLeft F (t x)).comp C.val.toLinearMap
    have he : t.comp u = v :=
      a.ext fun i => (LinearMap.congr_fun (h _ (Set.mem_range_self i)) x).symm
    exact LinearMap.congr_fun he ⟨y,hy⟩
  · rintro h _ ⟨i,rfl⟩
    exact LinearMap.ext fun x => (h x _ (a i).property).symm

variable [DecidableEq F]

def basis : GI.Position.Batches.IndexedBasis F (algebra C) :=
  let b := w.end.reindex finProdFinEquiv
  ⟨_,(centralBasis b (matrices a)).map (LinearEquiv.ofEq _ _
    (congrArg Subalgebra.toSubmodule (reduced a)))⟩

theorem length : (basis w a).1 ≤ n*n :=
  (centralRows_correct (w.end.reindex finProdFinEquiv) (matrices a)).1

end Commutant

namespace Family

variable (E : Family F G M)

variable (B : Family F H M) [DecidableEq F] {n m l : ℕ} (w : Basis (Fin n) F M)
    (a : Basis (Fin m) F E.coeff) (b : Basis (Fin l) F B.coeff)

def coordinates : GI.Position.Batches.IndexedBasis F (E.params B) :=
  ⟨_,((basis w a).2.prod (basis w b).2).reindex finSumFinEquiv⟩

theorem dimension : (E.coordinates B w a b).1 ≤ n*n+n*n :=
  Nat.add_le_add (length w a) (length w b)

end Family

end GI.Auxiliary.Residue
