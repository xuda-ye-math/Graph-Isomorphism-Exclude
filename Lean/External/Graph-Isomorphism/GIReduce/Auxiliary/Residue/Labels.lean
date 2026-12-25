module

public import GITheory.Auxiliary.Residue.Labels
public import GIReduce.Algebra.Finite.Centralizer
public import GIReduce.Algebra.Finite.Selection.Labels

@[expose] public section

/-!
# The list of primitive central idempotents

Find the center over the prime field by commuting with basis elements,
then run the Frobenius splitter on that commutative algebra. The length
of the list is bounded by the prime-field dimension of the input.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Center

open Module GI.FiniteAlgebra

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

variable {n : ℕ} (a : Basis (Fin n) F A)

theorem central : Subalgebra.centralizer F (Set.range a) = Subalgebra.center F A := by
  ext z
  rw [Subalgebra.mem_centralizer_iff,Subalgebra.mem_center_iff]
  refine ⟨fun h x => ?_,fun h x _ => h x⟩
  have e : commutatorMap F z = 0 := a.ext (fun i =>
    sub_eq_zero.mpr (h _ (Set.mem_range_self i)).symm)
  exact (sub_eq_zero.mp (LinearMap.congr_fun e x)).symm

variable [DecidableEq F]

def basis : Basis (Fin (centralRows a a).length) F (Subalgebra.center F A) :=
  (centralBasis a a).map (LinearEquiv.ofEq _ _
    (congrArg Subalgebra.toSubmodule (central a)))

structure Enumeration (A : Type*) [Ring A] (t : ℕ) where
  values : List (Label A)
  full : ∀ e, e ∈ values
  size : values.length ≤ t

variable {p k : ℕ} [Fact p.Prime] [Finite A] [IsSemisimpleRing A]

def prime [Algebra (ZMod p) A] (v : Basis (Fin n) (ZMod p) A) : Enumeration A n := by
  let b := basis v
  let c := Coordinates.fromBasis b
  let := b.equivFun.injective.decidableEq
  have := reduced (F := ZMod p) (A := A)
  refine ⟨(Solvable.labels c).map down,fun e => ?_,?_⟩
  · exact List.mem_map.mpr ⟨up e,Solvable.labels_full c _,rfl⟩
  refine (List.length_map (as := Solvable.labels c) (f := down)).le.trans
    ((Solvable.labels_length c).trans ?_)
  simpa only [c,b,Coordinates.fromBasis,List.length_map,List.length_finRange]
    using (centralRows_correct v v).1

def enumerate [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)
    (b : Basis (Fin n) F A) : Enumeration A (k*n) := by
  let : Algebra (ZMod p) A := Algebra.compHom A (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact prime ((d.smulTower b).reindex finProdFinEquiv)

end GI.Auxiliary.Residue.Center
