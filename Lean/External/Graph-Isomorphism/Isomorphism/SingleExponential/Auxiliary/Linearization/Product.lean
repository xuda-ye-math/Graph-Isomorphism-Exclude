module

public import GIReduce.Auxiliary.SingleExponential.Linearization.Basis
public import Isomorphism.SingleExponential.Auxiliary.Basis.Cartesian

@[expose] public section

/-!
# Ordered coordinates on the augmented space

The right summand is a vector space over the prime field.
Its coordinates follow the coefficient block.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM

namespace Product

theorem product_values {p n m : ℕ} [Fact p.Prime]
    {A B : Type} [AddCommGroup A] [Module (ZMod p) A]
    [AddCommGroup B] [Module (ZMod p) B]
    (a : Basis (Fin n) (ZMod p) A) (b : Basis (Fin m) (ZMod p) B) (x : A × B) :
    Elimination.values (axes (productBasis a b)).tests x =
      Elimination.values (axes a).tests x.1 ++ Elimination.values (axes b).tests x.2 := by
  simp only [Elimination.values,axes,Coordinates.fromBasis,consecutive n m,List.map_append,
    List.map_map,Function.comp_def,Basis.coord_apply,productBasis,Basis.repr_reindex_apply,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,Basis.prod_repr_inl,
    Basis.prod_repr_inr]

variable {α : Type} {Γ : Formula.Context α} {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {A B : α → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module (ZMod (p i)) (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module (ZMod (p i)) (B i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i)}

theorem shown (ha : Shown Γ a) (hb : Shown Γ b) :
    Shown Γ (fun i => productBasis (a i) (b i)) :=
  ⟨ha.prime,ha.size.add hb.size⟩

theorem pair {x : ∀ i, A i} {y : ∀ i, B i}
    (hx : Word Γ (fun i => vector (a i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i))) :
    Word Γ (fun i => vector (productBasis (a i) (b i)) (x i,y i)) :=
  (Atom.Pointwise.concat hx hy).congr fun i =>
    congrArg Codec.nat.list.put (product_values (a i) (b i) (x i,y i)).symm

theorem split (ha : Shown Γ a) {v : ∀ i, A i × B i}
    (hv : Word Γ (fun i => vector (productBasis (a i) (b i)) (v i))) :
    Word Γ (fun i => vector (a i) (v i).1) ∧ Word Γ (fun i => vector (b i) (v i).2) := by
  have h := hv.congr fun i => congrArg Codec.nat.list.put (product_values (a i) (b i) (v i))
  have len : Num Γ (fun i => (Elimination.values (axes (a i)).tests (v i).1).length) :=
    ha.width.congr fun _ => (List.length_map _).symm
  have e := Atom.Pointwise.split_word h len
  exact ⟨e.1.congr fun _ => congrArg Codec.nat.list.put List.take_left,
    e.2.congr fun _ => congrArg Codec.nat.list.put List.drop_left⟩

theorem fst (ha : Shown Γ a) (hb : Shown Γ b) :
    Map Γ (fun i => productBasis (a i) (b i)) a
      (fun i => LinearMap.fst (ZMod (p i)) (A i) (B i)) := by
  let d := fun i => n i + m i
  have h := shown ha hb
  refine ⟨h,ha,h.collect _ _ ?_⟩
  exact (split (ha.liftFin d) ((h.liftFin d).entry Sigma.snd (Num.finIndex Γ d))).1

end Product

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
