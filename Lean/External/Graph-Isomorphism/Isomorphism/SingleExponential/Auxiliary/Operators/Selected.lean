module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Stationary

@[expose] public section

/-!
# Handling the selected comparison

Use its full-label bit to choose between the displayed smaller
request and the successful lifts of the proper leaf.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Presented

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {k : α → ℕ} {d : ∀ i, Forest.Display (f i) (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Finite (V i)] [∀ i, Finite (C i)]
    {P : ∀ i, Anchor (Coefficients.constant (K := K i) (G := (f i).K) (C := C i)) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Presented Γ P b c (fun i => ordered (f i)) (fun i => (f i).localList))
variable (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (one : ∀ i, (P i).read (x i) = 1)
    (two : ∀ i, (P i).read (y i) = 1)
    (hb : Num Γ (fun i => 2 ^ (q i).degree)) {out : α → Bits}
variable (a : DomainWire.Listed Γ d) (small : ∀ i l, 12 * (d i).parts.n l ≤ (q i).degree)
    (rev : Bool)

include h hx hy one hb a

theorem by_selected (j : ∀ i, Fin (k i))
    (hi : ∀ i, Narrow.seek (d i).parts (small i) (P i) (x i) (y i) rev = some (j i))
    (z : Continuation Γ (fun i => ordered (f i)) c (fun i => selected (d i) (b i) (c i)
      (x i) (y i) (small i) (P i) (one i) rev (j i) (hi i)) out) : Word Γ out := by
  let D := fun i => (Narrow.mask (d i).parts (small i) rev (j i))ᶜ
  let Q := fun i => Narrow.test (d i).parts (small i) (P i) rev (j i)
  let T := fun i => (Q i).solutions (x i) (y i) = Set.univ
  have hj := h.located x y hx hy one a small rev j hi
  have v := omittedMask h.degree a j hj small rev
  have g := Domain.original v h.degree h.labels
  have test := h.success (fun _ => linear _) (fun i => (d i).gens (D i))
    (fun i => (d i).gens_top (D i)) g x y hx hy one rev
  apply cases_word (P := T) test
  · let e := @Subtype.val α T
    have proper (i : Subtype T) : (Q (e i)).D (x (e i)) ≠ ⊤ :=
      fun t => Narrow.found _ _ _ _ _ (hi (e i)) ⟨i.property,t⟩
    have w := (h.reindex e).projectedNative (fun i => x (e i)) (fun i => y (e i))
      (hx.reindex e) (hy.reindex e) (fun i => one (e i)) (fun _ => linear _)
      (fun i => (d (e i)).gens (D (e i))) (fun i => (d (e i)).gens_top (D (e i)))
      (Word.reindex g e) rev (fun i => i.property) proper
    apply z.proper e _ _ _ w
    intro i
    erw [selected,dite_eq_left i.property]
    rfl
  let e := @Subtype.val α (fun i => ¬T i)
  have w := (h.reindex e).cutReady (d := fun i => d (e i)) (fun i => x (e i))
    (fun i => y (e i)) (hx.reindex e) (hy.reindex e) (fun i => one (e i))
    (Word.reindex a e) (fun i => small (e i)) rev (hb.reindex e) (fun i => j (e i))
    (hj.reindex e) (fun i => i.property)
  apply z.cut e _ _ w
  intro i
  erw [selected,dite_eq_right i.property]

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
