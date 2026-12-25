module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber
public import GIMachine.First.Atom.Pointwise.Points
public import GIReduce.Auxiliary.Residue.Diagonal

@[expose] public section

/-!
# Product coordinates for the diagonal test

The two parts of a row occupy consecutive blocks in the chosen order.
The cut point is the dimension of the first factor.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Residue.Diagonal

theorem consecutive (n m : ℕ) :
    List.finRange (n + m) = (List.finRange n).map (Fin.castAdd m) ++
      (List.finRange m).map (Fin.natAdd n) := by
  apply List.ext_getElem
  · simp
  intro i hi _
  by_cases h : i < n
  · rw [List.getElem_append_left (by simpa using h),List.getElem_map]
    apply Fin.ext
    simp
  rw [List.getElem_append_right (by simpa using le_of_not_gt h),List.getElem_map]
  apply Fin.ext
  simp [Nat.add_sub_of_le (le_of_not_gt h)]

theorem product_values {p n m : ℕ} [Fact p.Prime]
    {A B : Type} [Ring A] [Algebra (ZMod p) A] [Ring B] [Algebra (ZMod p) B]
    (a : Basis (Fin n) (ZMod p) A) (b : Basis (Fin m) (ZMod p) B) (x : A × B) :
    Elimination.values (axes (productBasis a b)).tests x =
      Elimination.values (axes a).tests x.1 ++ Elimination.values (axes b).tests x.2 := by
  simp only [Elimination.values,axes,Coordinates.fromBasis,consecutive n m,List.map_append,
    List.map_map,Function.comp_def,Basis.coord_apply,productBasis,Basis.repr_reindex_apply,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,Basis.prod_repr_inl,
    Basis.prod_repr_inr]

variable {α : Type} {Γ : Formula.Context α} {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {A B : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Ring (B i)] [∀ i, Algebra (ZMod (p i)) (B i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i)}

theorem Shown.product (ha : Shown Γ a) (hb : Shown Γ b) :
    Shown Γ (fun i => productBasis (a i) (b i)) :=
  ⟨ha.prime,ha.size.add hb.size⟩

theorem paired {x : ∀ i, A i} {y : ∀ i, B i}
    (hx : Word Γ (fun i => vector (a i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i))) :
    Word Γ (fun i => vector (productBasis (a i) (b i)) (x i,y i)) :=
  (Atom.Pointwise.concat hx hy).congr fun i =>
    congrArg Codec.nat.list.put (product_values (a i) (b i) (x i,y i)).symm

theorem parts (ha : Shown Γ a) {v : ∀ i, A i × B i}
    (hv : Word Γ (fun i => vector (productBasis (a i) (b i)) (v i))) :
    Word Γ (fun i => vector (a i) (v i).1) ∧ Word Γ (fun i => vector (b i) (v i).2) := by
  have h := hv.congr fun i => congrArg Codec.nat.list.put (product_values (a i) (b i) (v i))
  have len : Num Γ (fun i => (Elimination.values (axes (a i)).tests (v i).1).length) :=
    ha.width.congr fun _ => (List.length_map _).symm
  have e := Atom.Pointwise.split_word h len
  exact ⟨e.1.congr fun _ => congrArg Codec.nat.list.put List.take_left,
    e.2.congr fun _ => congrArg Codec.nat.list.put List.drop_left⟩

theorem productRing (ha : Nonunit.Visible Γ a) (hb : Nonunit.Visible Γ b) :
    Nonunit.Visible Γ (fun i => productBasis (a i) (b i)) := by
  refine ⟨ha.prime,ha.size.add hb.size,paired ha.one hb.one,?_⟩
  intro β Δ e f x y hx hy
  have h : Shown Γ a := ⟨ha.prime,ha.size⟩
  obtain ⟨hx₁,hx₂⟩ := parts (h.weaken f) hx
  obtain ⟨hy₁,hy₂⟩ := parts (h.weaken f) hy
  exact paired ((ha.weaken f).mul _ _ hx₁ hy₁) ((hb.weaken f).mul _ _ hx₂ hy₂)

theorem Map.product {l t : α → ℕ} {U V : α → Type}
    [∀ i, Ring (U i)] [∀ i, Algebra (ZMod (p i)) (U i)]
    [∀ i, Ring (V i)] [∀ i, Algebra (ZMod (p i)) (V i)]
    {u : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (U i)}
    {v : ∀ i, Basis (Fin (t i)) (ZMod (p i)) (V i)}
    {f : ∀ i, A i →ₗ[ZMod (p i)] U i} {g : ∀ i, B i →ₗ[ZMod (p i)] V i}
    (hf : Map Γ a u f) (hg : Map Γ b v g) :
    Map Γ (fun i => productBasis (a i) (b i)) (fun i => productBasis (u i) (v i))
      (fun i => (f i).prodMap (g i)) := by
  let s := fun i => n i + m i
  have h := hf.source.product hg.source
  refine ⟨h,hf.target.product hg.target,h.collect _ _ ?_⟩
  obtain ⟨hx,hy⟩ := parts (hf.source.liftFin s)
    ((h.liftFin s).entry Sigma.snd (Num.finIndex Γ s))
  exact paired ((hf.liftFin s).apply _ hx) ((hg.liftFin s).apply _ hy)

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
