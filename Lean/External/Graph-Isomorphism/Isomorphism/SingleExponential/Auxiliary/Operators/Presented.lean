module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Action
public import Isomorphism.SingleExponential.Auxiliary.Operators.Answers

@[expose] public section

/-!
# Aligned permutation and operator tables

The parent list supplies one prime-coordinate matrix per permutation.
Any displayed label can then be evaluated, including the generators
of the omitted subgroup. The returned order is the supplied order.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K G C V : α → Type} [∀ i, Field (K i)] [∀ i, Group (G i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {B : ∀ i, Coefficients (K i) (G i) (C i)}
open GI.Faithful

structure Presented (Γ : Formula.Context α) (P : ∀ i, Anchor (B i) (V i))
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    {s : α → ℕ} (u : ∀ i, G i →* Perm (s i)) (l : ∀ i, List (G i)) : Prop where
  display : Display Γ P b c
  faithful : ∀ i, Function.Injective (u i)
  top : ∀ i, listGroup (l i) = ⊤
  degree : Num Γ s
  labels : PermList Γ (fun i => (l i).map (u i))
  action : Word Γ (fun i => matrix (rowEndBasis (b i))
    ((l i).map fun g => ((P i).ρ.prime (p i) g).val))

namespace Presented

variable {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {s : α → ℕ} {u : ∀ i, G i →* Perm (s i)} {l : ∀ i, List (G i)}
    (h : Presented Γ P b c u l)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Presented Δ (fun i => P (e i)) (fun i => b (e i)) (fun i => c (e i))
      (fun i => u (e i)) (fun i => l (e i)) :=
  ⟨h.display.weaken f,fun i => h.faithful (e i),fun i => h.top (e i),
    h.degree.weaken f,Word.weaken h.labels f,h.action.weaken f⟩

theorem liftFin (k : α → ℕ) :
    Presented (Γ.bindFin k) (fun z => P z.1) (fun z => b z.1) (fun z => c z.1)
      (fun z => u z.1) (fun z => l z.1) := h.weaken ⟨some,fun _ _ => rfl⟩

theorem count : Num Γ (fun i => (l i).length) :=
  h.labels.count.congr fun _ => List.length_map _

theorem atLabel (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => vector (rowEndBasis (b i)) ((P i).ρ.prime (p i) (g i)).val) :=
  AnchorRAM.evaluate u h.faithful (fun i => (P i).ρ.prime (p i))
    h.display.read.source.endRing h.degree l h.top h.labels h.action g hg

theorem shift (y : ∀ i, V i) (hy : Word Γ (fun i => vector (b i) (y i)))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => vector (b i) ((P i).ρ.act (g i)⁻¹ (y i))) := by
  have s := h.display.read.source
  have u := BasisRAM.inverse s.endRing (fun i => (P i).ρ.prime (p i) (g i)) (h.atLabel g hg)
  apply (s.eval _ u y hy).congr
  intro i
  rw [← map_inv]
  rfl

theorem rows {H : ∀ i, Subgroup (G i)} (w : ∀ i, H i ≤ (B i).σ.ker) (a : ∀ i, List (H i))
    (ha : PermList Γ (fun i => (a i).map ((u i).comp (H i).subtype))) :
    Word Γ (fun i => matrix (rowEndBasis (b i)) ((a i).map ((P i).ρ.over (ZMod (p i)) (w i)))) :=
  list_map (l := a) (f := fun i => (P i).ρ.over (ZMod (p i)) (w i))
    (Atom.Probe.count (l := a) (f := fun i => (u i).comp (H i).subtype) ha)
    ((h.liftFin fun i => (a i).length).atLabel (fun z => ((a z.1).get z.2).val)
      (Atom.Probe.entries (l := a) (f := fun i => (u i).comp (H i).subtype) ha h.degree))

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
