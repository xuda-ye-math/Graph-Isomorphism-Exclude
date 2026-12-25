module

public import GIReduce.Algebra.Finite.ExtensionRows
public import Mathlib.Data.List.OfFn
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Flattening an extension-field basis in vector-major order

The lower coordinate of each pair varies fastest. In particular every
coefficient occupies a consecutive block of the same number of residues.
-/

noncomputable section

namespace GI.FiniteAlgebra.ExtensionRows

open Module

variable {k n : ℕ}

theorem pairs {α : Type} (f : Fin (n*k) → α) :
    (List.finRange (n*k)).map f =
      (List.finRange n).flatMap fun i =>
        (List.finRange k).map fun j => f (finProdFinEquiv (i,j)) := by
  rw [← List.ofFn_eq_map,List.ofFn_mul,List.flatMap_def]
  simp only [List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg (fun g => (List.finRange n).map g)
  funext i
  apply congrArg (fun g => (List.finRange k).map g)
  funext j
  apply congrArg f
  apply Fin.ext
  exact (Nat.add_comm _ _).trans (congrArg (j.val + ·) (Nat.mul_comm _ _))

variable {F K V : Type} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    (b : Basis (Fin k) F K) (c : Basis (Fin n) K V)

def tower : Basis (Fin (n*k)) F V :=
  (b.smulTower' c).reindex finProdFinEquiv

theorem tower_apply (i : Fin n) (j : Fin k) :
    tower b c (finProdFinEquiv (i,j)) = b j • c i := by
  rw [tower,Basis.reindex_apply,Equiv.symm_apply_apply,Basis.smulTower'_apply]

theorem tower_repr (x : V) (i : Fin n) (j : Fin k) :
    (tower b c).repr x (finProdFinEquiv (i,j)) = b.repr (c.repr x i) j := by
  rw [tower,Basis.repr_reindex_apply,Equiv.symm_apply_apply,Basis.smulTower'_repr]

theorem tower_rows :
    (List.finRange (n*k)).map (tower b c) =
      expand b (Coordinates.fromBasis c).gens := by
  rw [pairs]
  simp only [expand,Transport.expandRows,Coordinates.fromBasis,List.flatMap_map,List.map_map,Function.comp_def,
    tower_apply]

theorem tower_tests :
    (Coordinates.fromBasis (tower b c)).tests =
      (Transport.expanded (Coordinates.fromBasis b) (Coordinates.fromBasis c)).tests := by
  change (List.finRange (n*k)).map (tower b c).coord = _
  rw [pairs]
  simp only [Transport.expanded,Coordinates.fromBasis,List.flatMap_map,List.map_map,
    Function.comp_def]
  apply congrArg (fun g => (List.finRange n).flatMap g)
  funext i
  apply congrArg (fun g => (List.finRange k).map g)
  funext j
  apply LinearMap.ext
  intro x
  exact tower_repr b c x i j

end GI.FiniteAlgebra.ExtensionRows
