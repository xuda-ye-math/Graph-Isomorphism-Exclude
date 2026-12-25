module

public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.Blocks
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Product
public import Isomorphism.SingleExponential.Auxiliary.Operators.Column
public import GIMachine.Quartic.Affine.Scalars.Coordinates

@[expose] public section

/-!
# Reading and writing an ordered product of equal-width vector blocks
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Blocks

open Formula First GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM LinearizationRAM

variable {α : Type} {Γ : Formula.Context α} {p n k m : α → ℕ}
    [∀ i, Fact (p i).Prime] {K : α → Type} [∀ i, AddCommGroup (K i)]
    [∀ i, Module (ZMod (p i)) (K i)]
    {V : ∀ i, Fin (k i) → Type} [∀ i j, AddCommGroup (V i j)]
    [∀ i j, Module (ZMod (p i)) (V i j)]
    (a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (K i))
    (b : ∀ i j, Basis (Fin (m i)) (ZMod (p i)) (V i j))

theorem shown (ha : Shown Γ a) (hk : Num Γ k) (hm : Num Γ m) :
    Shown Γ (fun i => blockBasis (a i) (b i)) :=
  ⟨ha.prime,ha.size.add (hk.mul hm)⟩

theorem packTail (hk : Num Γ k) (hm : Num Γ m)
    (x : ∀ i j, V i j)
    (hv : Word (Γ.bindFin k) (fun z => vector (b z.1 z.2) (x z.1 z.2))) :
    Word Γ (fun i => vector (tail (b i)) (x i)) := by
  let d := fun i => k i * m i
  let u := fun z : Σ i, Fin (d i) => z.2.divNat
  let v := fun z : Σ i, Fin (d i) => z.2.modNat
  have hi := Num.finIndex Γ d
  have hm' := hm.liftFin d
  have hu : Num (Γ.bindFin d) (fun z => (u z).val) := Atom.Prime.divide hi hm'
  have hw : Word (Γ.bindFin d) (fun z => vector (b z.1 (u z)) (x z.1 (u z))) := by
    apply (hu.add (Num.const _ 1)).ones.letWord
    apply hv.pull (Δ := (Γ.bindFin d).adjoin (fun z => ones ((u z).val+1)))
      (fun z => ⟨z.1,u z⟩) (Option.map (@some Γ.Key))
    rintro (_|_) _ <;> rfl
  apply pack_residues (fun i => tail (b i)) x (hk.mul hm)
  exact (basis_residue (Γ := Γ.bindFin d) (p := fun z => p z.1)
    (n := fun z => m z.1) (V := fun z => V z.1 (u z))
    (c := fun z => b z.1 (u z)) (v := fun z => x z.1 (u z))
    (r := v) hw (Coeff.residue hi hm')).congr fun z => (locate (b z.1) (x z.1) z.2).symm

theorem getTail (hm : Num Γ m)
    (x : ∀ i j, V i j)
    (hw : Word Γ (fun i => vector (tail (b i)) (x i)))
    (r : ∀ i, Fin (k i)) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => vector (b i (r i)) (x i (r i))) := by
  let u := fun z : Σ i, Fin (m i) => index (k z.1) (m z.1) ⟨r z.1,z.2⟩
  have hu : Num (Γ.bindFin m) (fun z => (u z).val) :=
    (Num.finIndex Γ m).add ((hm.mul hr).liftFin m)
  apply pack_residues (fun i => b i (r i)) _ hm
  exact (basis_residue (Γ := Γ.bindFin m) (p := fun z => p z.1)
    (n := fun z => k z.1 * m z.1) (V := fun z => ∀ j, V z.1 j)
    (c := fun z => tail (b z.1)) (v := fun z => x z.1)
    (r := u) (hw.liftFin m) hu).congr fun z => coordinate (b z.1) (x z.1) (r z.1) z.2

theorem pack (hk : Num Γ k) (hm : Num Γ m) (x : ∀ i, K i × (∀ j, V i j))
    (hx : Word Γ (fun i => vector (a i) (x i).1))
    (hv : Word (Γ.bindFin k) (fun z => vector (b z.1 z.2) ((x z.1).2 z.2))) :
    Word Γ (fun i => vector (blockBasis (a i) (b i)) (x i)) :=
  Product.pair hx (packTail b hk hm (fun i => (x i).2) hv)

theorem head (ha : Shown Γ a) (x : ∀ i, K i × (∀ j, V i j))
    (hw : Word Γ (fun i => vector (blockBasis (a i) (b i)) (x i))) :
    Word Γ (fun i => vector (a i) (x i).1) :=
  (Product.split (b := fun i => tail (b i)) (v := x) ha hw).1

theorem get (ha : Shown Γ a) (hm : Num Γ m) (x : ∀ i, K i × (∀ j, V i j))
    (hw : Word Γ (fun i => vector (blockBasis (a i) (b i)) (x i)))
    (r : ∀ i, Fin (k i)) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => vector (b i (r i)) ((x i).2 (r i))) :=
  getTail b hm (fun i => (x i).2)
    (Product.split (b := fun i => tail (b i)) (v := x) ha hw).2 r hr

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Blocks
