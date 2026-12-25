module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformRows

@[expose] public section

/-!
# Collecting the five bases in the entry format
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt standardBasis Row.block


variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

theorem collectRows {p m n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V W : α → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (W i))
    (T : ∀ i, V i → W i) (hp : Num Γ p) (hn : Num Γ n)
    (ht : Word (Γ.bindFin n) (fun z => vector (c z.1) (T z.1 (b z.1 z.2)))) :
    Word Γ (fun i => matrix (c i) ((List.finRange (n i)).map fun j => T i (b i j))) :=
  (Shown.collect (b := b) ⟨hp,hn⟩ c T ht).congr fun i => columns_eq (b i) (c i) (T i)

theorem subRows {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {C : ∀ i, Submodule (ZMod (p i)) (V i)} (h : Subbasis Γ b C) :
    Word Γ (fun i => matrix (b i)
      ((List.finRange (standardBasis (b i) (C i)).1).map fun j =>
        ((standardBasis (b i) (C i)).2 j).val)) :=
  h.images.congr fun i => columns_eq _ _ (C i).subtype

abbrev Row.vecBasis (r : Row) := cellVBasisCore r.cell r.options r.vb.2

namespace Seen

variable (h : Seen Γ r)
include h

theorem rowsV : Word Γ (fun i => BasisRAM.matrix (r i).ambient
    ((List.finRange ((r i).count * (r i).vb.1)).map fun j => ((r i).vecBasis j).val)) := by
  let n := fun i => (r i).count * (r i).vb.1
  exact collectRows (fun i => (r i).vecBasis) (fun i => (r i).ambient)
    (fun _ => Subtype.val) h.given.algebra.prime (h.count.mul h.vb.size)
    ((h.liftFin n).basisV Sigma.snd (Num.finIndex Γ n))

theorem rowsP : Word Γ (fun i => BasisRAM.matrix (r i).ambient
    ((List.finRange (1 + (r i).ub.1)).map fun j => ((r i).pBasis j).val)) := by
  let n := fun i => 1 + (r i).ub.1
  exact collectRows (fun i => (r i).pBasis) (fun i => (r i).ambient)
    (fun _ => Subtype.val) h.given.algebra.prime ((Num.const _ 1).add h.ub.size)
    ((h.liftFin n).basisP Sigma.snd (Num.finIndex Γ n))

theorem rowsR : Word Γ (fun i => BasisRAM.matrix (r i).ambient
    ((List.finRange ((r i).vb.1 + 1)).map fun j => ((r i).rBasis j).val)) := by
  let n := fun i => (r i).vb.1 + 1
  exact collectRows (fun i => (r i).rBasis) (fun i => (r i).ambient)
    (fun _ => Subtype.val) h.given.algebra.prime (h.vb.size.add (Num.const _ 1))
    ((h.liftFin n).basisR Sigma.snd (Num.finIndex Γ n))

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
