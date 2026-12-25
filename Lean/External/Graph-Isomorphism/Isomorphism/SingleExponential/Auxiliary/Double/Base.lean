module

public import Isomorphism.SingleExponential.Auxiliary.Double.Read

@[expose] public section

/-!
# Restricting the extension convention to the prime field

A singleton tower neither duplicates nor reorders any coordinate.
These equalities concern the actual rows, including their headers,
so the original prime-field procedures can be used unchanged.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed

open ExtensionRows Elimination GI.RAM.Quartic.Affine.Radical

namespace Base

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V)

abbrev prime (p : ℕ) [Fact p.Prime] := Basis.singleton (Fin 1) (ZMod p)
abbrev collapsed := tower (prime p) b

theorem at_index (i : Fin (n*1)) : collapsed b i = b (i.cast (Nat.mul_one n)) := by
  rw [collapsed,tower,Basis.reindex_apply,Basis.smulTower'_apply,prime,
    Basis.singleton_apply,one_smul]
  apply congrArg b
  exact Fin.ext (Nat.div_one _)

theorem generators :
    (Coordinates.fromBasis (collapsed b)).gens = (Coordinates.fromBasis b).gens := by
  apply List.ext_getElem
  · simp [Coordinates.fromBasis]
  intro i hi hj
  simp only [Coordinates.fromBasis,List.getElem_map,List.getElem_finRange,at_index]
  rfl

theorem coordinate (i : Fin (n*1)) :
    (collapsed b).coord i = b.coord (i.cast (Nat.mul_one n)) := by
  apply LinearMap.ext
  intro v
  rw [Basis.coord_apply,collapsed,tower,Basis.repr_reindex_apply,Basis.smulTower'_repr,prime,
    Basis.singleton_repr,Basis.coord_apply]
  exact congrArg ((b.repr v) ·) (Fin.ext (Nat.div_one _))

theorem tests :
    (Coordinates.fromBasis (collapsed b)).tests = (Coordinates.fromBasis b).tests := by
  apply List.ext_getElem
  · simp [Coordinates.fromBasis]
  intro i hi hj
  simp only [Coordinates.fromBasis,List.getElem_map,List.getElem_finRange,coordinate]
  rfl

theorem matrix (f : V → V) :
    rows (Coordinates.fromBasis (collapsed b)).tests
      ((List.finRange (n*1)).map fun i => f (collapsed b i)) =
      rows (Coordinates.fromBasis b).tests ((Coordinates.fromBasis b).gens.map f) := by
  rw [tests,← generators b]
  simp only [Coordinates.fromBasis,List.map_map,Function.comp_def]

variable {A : Type} [Ring A] [Algebra (ZMod p) A]
    (a : Basis (Fin n) (ZMod p) A)

private theorem products :
    table a = Codec.nat.list.list.list.put ((Coordinates.fromBasis a).gens.map fun x =>
      (Coordinates.fromBasis a).gens.map fun y =>
        values (Coordinates.fromBasis a).tests (x * y)) := by
  simp only [table,basisTests,Coordinates.fromBasis,List.map_map,Function.comp_def]

theorem constants : table (collapsed a) = table a := by
  rw [products,products,tests,generators]

theorem prime_table : table (prime p) = Codec.nat.list.list.list.put [[[1]]] := by
  simp only [table,prime,show List.finRange 1 = [0] by decide,
    List.map_cons,List.map_nil,Basis.singleton_apply,one_mul,basis_values,
    Basis.singleton_repr,ZMod.val_one]

end Base

end GI.RAM.Auxiliary.SingleExponential.Double
