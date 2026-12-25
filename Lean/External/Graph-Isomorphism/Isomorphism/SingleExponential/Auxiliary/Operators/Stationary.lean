module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Continuation

@[expose] public section

/-!
# Resolving the stationary source

The transfer bit distinguishes an empty answer. If it passes,
the dimension of the exact commutant distinguishes a completely
free action from a proper native leaf.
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
open GI.Faithful

namespace Presented

variable {P : ∀ i, Anchor (Coefficients.constant (K := K i) (G := G i) (C := C i)) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {s : α → ℕ} {u : ∀ i, G i →* Perm (s i)} {l : ∀ i, List (G i)}
    (h : Presented Γ P b c u l)
variable [∀ i, Finite (V i)] [∀ i, Finite (C i)]
variable (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (one : ∀ i, (P i).read (x i) = 1)
    (two : ∀ i, (P i).read (y i) = 1)
variable {out : α → Bits} (fixed : ∀ i g, (P i).ρ.act g (x i) = x i)

include h hx hy one two

omit hx hy one two [∀ i, Finite (V i)] [∀ i, Finite (C i)] in
theorem reindex (e : β → α) :
    Presented (Γ.reindex e) (fun i => P (e i)) (fun i => b (e i)) (fun i => c (e i))
      (fun i => u (e i)) (fun i => l (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem by_stationary
    (z : Continuation Γ u c (fun i => stationary (P i) (b i) (c i)
      (x i) (y i) (one i) (two i) (s i) (fixed i)) out) : Word Γ out := by
  let T := fun i => 1 ∈ (P i).exactTest.solutions (x i) (y i)
  have eq (i : Subtype T) := stationary_full (fixed i.val) i.property
  apply cases_word (P := T) (h.transfer x y hx hy one two)
  · let e := @Subtype.val α T
    let A := fun i : Subtype T => (P (e i)).centralizer (x (e i)) = ⊤
    apply cases_word (P := A) ((h.unrestricted x hx one).reindex e)
    · let f := @Subtype.val (Subtype T) A
      have r := fun i : Subtype A =>
        (P (e (f i))).exactTest.unrestricted (eq (f i)) i.property
      apply z.all (e ∘ f) r (fun i => ((P (e (f i))).exact_free (r i) (f i).property).2)
      intro i
      erw [stationary,dite_eq_left (f i).property,dite_eq_left i.property]
    let f := @Subtype.val (Subtype T) (fun i => ¬ A i)
    have hn := (h.reindex (e ∘ f)).exactNative (fun i => x (e (f i))) (fun i => y (e (f i)))
      (hx.reindex (e ∘ f)) (hy.reindex (e ∘ f)) (fun i => one (e (f i))) (fun i => two (e (f i)))
      (fun i => eq (f i)) (fun i => i.property)
    apply z.proper (e ∘ f) _ _ _ hn
    intro i
    erw [stationary,dite_eq_left (f i).property,dite_eq_right i.property]
    rfl
  let e := @Subtype.val α (fun i => ¬T i)
  apply z.reject e (fun i => stationary_empty (fixed (e i)) i.property)
  intro i
  erw [stationary,dite_eq_right i.property]

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
