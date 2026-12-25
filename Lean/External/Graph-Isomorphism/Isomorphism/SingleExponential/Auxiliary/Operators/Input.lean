module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Evaluate
public import Isomorphism.SingleExponential.Auxiliary.Operators.Kernel
public import Isomorphism.SingleExponential.Auxiliary.Operators.Labels
public import Isomorphism.SingleExponential.Auxiliary.Operators.Row
public import Isomorphism.SingleExponential.Auxiliary.Forest.ShortList
public import GIReduce.Auxiliary.SingleExponential.Operators.Trials

@[expose] public section

/-!
# Input tables for small invariant spaces

The algebra and automorphisms use prime-field coordinates. The given
permutation and matrix lists agree in order, including repetitions.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM Equiv
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators.Escape GI.Position.Batches

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {X G F A : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Group (G i)] [∀ i, Field (F i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (F i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Algebra (F i) (A i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)]

structure Input (Γ : Formula.Context α)
    (d : ∀ i, Tables.Subset.Domain (X i)) (π : ∀ i, G i →* Perm (X i))
    (ρ : ∀ i, G i →* A i ≃ₐ[F i] A i) (l : ∀ i, List (G i))
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)) : Prop where
  faithful : ∀ i, Function.Injective (π i)
  top : ∀ i, listGroup (l i) = ⊤
  degree : Num Γ (fun i => Fintype.card (X i))
  budget : Num Γ (fun i => 2 ^ Fintype.card (X i))
  algebra : Nonunit.Visible Γ b
  perms : PermList Γ (fun i => (l i).map (ShortRAM.action (π i) (d i)))
  matrices : Word Γ (fun i => matrix (rowEndBasis (b i)) ((l i).map (image (ρ i) (p i))))

namespace Input

variable
    {d : ∀ i, Tables.Subset.Domain (X i)} {π : ∀ i, G i →* Perm (X i)}
    {ρ : ∀ i, G i →* A i ≃ₐ[F i] A i} {l : ∀ i, List (G i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Input Γ d π ρ l b)
include h

theorem space : Shown Γ b := ⟨h.algebra.prime,h.algebra.size⟩

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Input Δ (fun i => d (e i)) (fun i => π (e i)) (fun i => ρ (e i))
      (fun i => l (e i)) (fun i => b (e i)) :=
  ⟨fun i => h.faithful (e i),fun i => h.top (e i),h.degree.weaken f,h.budget.weaken f,
    h.algebra.weaken f,Word.weaken h.perms f,h.matrices.weaken f⟩

theorem liftFin (k : α → ℕ) :
    Input (Γ.bindFin k) (fun z => d z.1) (fun z => π z.1) (fun z => ρ z.1)
      (fun z => l z.1) (fun z => b z.1) :=
  h.weaken ⟨some,fun _ _ => rfl⟩

theorem atLabel (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => ShortRAM.action (π i) (d i) (g i))) :
    Map Γ b b (fun i => (ρ i (g i)).toLinearMap.restrictScalars (ZMod (p i))) :=
  evaluate ρ (fun i => ShortRAM.action (π i) (d i))
    (fun i => (ShortRAM.board (d i)).rank.permCongrHom.injective.comp (h.faithful i))
    h.space h.degree l h.top h.perms h.matrices g hg

theorem short :
    PermList Γ (fun i => (Forest.ShortList.short (π i) (h.faithful i) (d i)).map
      (ShortRAM.action (π i) (d i))) :=
  ShortRAM.short π h.faithful d l h.top h.degree h.budget h.perms

variable [∀ i, Finite (A i)] [∀ i, IsSemisimpleRing (A i)]
open GI.Auxiliary.SingleExponential.Operators.LabelOrder

theorem labels :
    Word Γ (fun i => matrix (b i) ((values (b i)).map Subtype.val)) :=
  centralLabels h.algebra

theorem count : Num Γ (fun i => (values (b i)).length) :=
  (Elimination.count h.labels).congr fun _ => List.length_map _

theorem atIndex (j : ∀ i, Fin (values (b i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (b i) ((values (b i)).get (j i)).val) :=
  h.space.image (fun _ => Subtype.val) h.labels j hj

end Input
end GI.RAM.Auxiliary.SingleExponential.EscapeRAM
