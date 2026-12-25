module

public import Isomorphism.SingleExponential.Auxiliary.Double.Padded

@[expose] public section

/-!
# Multiplication and right actions of matrix units

The opposite multiplication table and the precomposition matrices
share one entry formula. A nonzero entry contributes one matrix unit
in the original output-major order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed

open GI.Position.Batches Elimination RestoreRAM

namespace Padded

section

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V)

theorem product (i j : Fin (n*n)) :
    unitsBasis b j * unitsBasis b i =
      if i.divNat.val = j.modNat.val then unitsBasis b (finProdFinEquiv (j.divNat,i.modNat))
      else 0 := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp,unit_eq b i,LinearMap.smulRight_apply,map_smul,
    unit_eq b j,LinearMap.smulRight_apply,Basis.coord_apply b j.modNat,Basis.repr_self,Finsupp.single_apply]
  by_cases e : i.divNat = j.modNat
  · rw [ite_eq_left (congrArg Fin.val e),ite_eq_left e,one_smul]
    have d : (finProdFinEquiv (j.divNat,i.modNat)).divNat = j.divNat :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j.divNat,i.modNat))
    have m : (finProdFinEquiv (j.divNat,i.modNat)).modNat = i.modNat :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j.divNat,i.modNat))
    rw [unit_eq,d,m,LinearMap.smulRight_apply]
  · rw [ite_eq_right (mt Fin.ext e),ite_eq_right e,zero_smul,smul_zero,LinearMap.zero_apply]

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)) (hp : Num Γ p) (hn : Num Γ n)

include hp hn

theorem unit_product (r s : ∀ i, Fin (n i * n i))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => row (units (b i)).tests
      (unitsBasis (b i) (s i) * unitsBasis (b i) (r i))) := by
  obtain ⟨ri,rj⟩ := indices (m := n) hn r hr
  obtain ⟨si,sj⟩ := indices (m := n) hn s hs
  let t := fun i => finProdFinEquiv ((s i).divNat,(r i).modNat)
  have ht : Num Γ (fun i => (t i).val) := rj.add (hn.mul si)
  have pos := Nonunit.basis_row (fun i => unitsBasis (b i)) t hp (hn.mul hn) ht
  have neg := Elimination.zero_row (fun i => (units (b i)).tests)
    (Nonunit.basis_width (fun i => unitsBasis (b i)) (hn.mul hn))
  apply (Word.iteEq ri sj pos neg).congr
  intro i
  rw [product]
  split <;> rfl

theorem precomposed (r : ∀ i, Fin (n i*n i)) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => rows (units (b i)).tests ((units (b i)).gens.map
      (fun y => y * unitsBasis (b i) (r i)))) := by
  let m := fun i => n i * n i
  let f := fun i (y : End (ZMod (p i)) (V i)) => y * unitsBasis (b i) (r i)
  exact Standard.columns (fun i => unitsBasis (b i)) (hn.mul hn)
    (fun i => (units (b i)).tests) f
    (unit_product (p := fun z : Σ i, Fin (m i) => p z.1) (V := fun z => V z.1)
      (n := fun z => n z.1) (fun z => b z.1) (hp.liftFin m) (hn.liftFin m)
      (fun z => r z.1) Sigma.snd (hr.liftFin m) (Num.finIndex Γ m))

theorem constants :
    Word Γ (fun i => GI.RAM.Quartic.Affine.Radical.table (rowEndBasis (b i))) := by
  let m := fun i => n i * n i
  let l := fun i => List.finRange (m i)
  let k := fun i => (l i).length
  let r := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have len : Num Γ k := (hn.mul hn).congr fun _ => List.length_finRange.symm
  have hr : Num (Γ.bindFin k) (fun z => (r z).val) :=
    (Num.finIndex Γ k).congr fun z => by
      simp only [r,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have part := precomposed (p := fun z : Σ i, Fin (k i) => p z.1) (V := fun z => V z.1)
    (n := fun z => n z.1) (fun z => b z.1) (hp.liftFin k) (hn.liftFin k) r hr
  let values := fun i j => (l i).map fun t =>
    Elimination.values (columns (b i)) (rowEndBasis (b i) j * rowEndBasis (b i) t)
  apply First.Quartic.Inflation.Affine.collect Codec.nat.list.list l values len
  apply part.congr
  intro z
  simp only [values,columns,Elimination.rows,Elimination.values,units,Coordinates.fromBasis,
    rowEndBasis,unitsBasis,List.map_map,Function.comp_def,Basis.coord_apply,r,l,m]
  rfl

end Padded

end GI.RAM.Auxiliary.SingleExponential.Double
