module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Receive
public import Isomorphism.SingleExponential.Auxiliary.Operators.Scan

@[expose] public section

/-!
# Ready smaller requests in either projection direction

The reverse case uses the same label tables and the opposite
coefficient basis. In both directions the restoration is available
under every extension of the input context.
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

section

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
    [∀ i, Finite (V i)]
    {B : ∀ i, Coefficients (K i) (f i).K (C i)}
    {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Presented Γ P b c (fun i => ordered (f i)) (fun i => (f i).localList))

include h

theorem retainedReady
    (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (hb : Num Γ (fun i => 2 ^ (q i).degree))
    (v : Domain Γ d r) (w : Domain Γ d (fun i => (r i)ᶜ))
    (hd : ∀ i, (d i).parts.Balanced (r i))
    (a : ∀ i, (d i).parts.block (r i)ᶜ ≤ (B i).σ.ker)
    (j : ∀ i, (d i).parts.block (r i) ≤ (B i).σ.ker) (pos : ∀ i, 0 < n i)
    {S T : ∀ i, Set (f i).K} (strict : ∀ i, T i ≠ Set.univ) (keeps : ∀ i, S i ⊆ T i)
    (e : ∀ i, T i = (d i).parts.mask (r i) ⁻¹'
      ((P i).request (ZMod (p i)) (a i) (j i) (cross_compl (d i).parts (r i))).solutions (x i) (y i)) :
    Ready Γ (fun i => ordered (f i)) (fun i =>
      retained (d i) (b i) (c i) (x i) (y i) (r i) (hd i) (P i)
      (a i) (j i) (pos i) (strict i) (keeps i) (e i)) := by
  let z := fun i => retained (d i) (b i) (c i) (x i) (y i) (r i) (hd i) (P i)
      (a i) (j i) (pos i) (strict i) (keeps i) (e i)
  have degree : Num Γ (fun i => (z i).job.degree) := Domain.degree v
  refine ⟨?_,degree,smaller_budget z hb degree,?_⟩
  · exact h.send a (fun i => (d i).gens (r i)ᶜ) (fun i => (d i).gens_top (r i)ᶜ)
      (Domain.original w h.degree h.labels) j (fun i => cross_compl (d i).parts (r i))
      (fun i => (d i).action (r i)) (fun i => (d i).faithful (r i))
      (fun i => (d i).gens (r i)) (fun i => (d i).gens_top (r i))
      pos x y hx hy degree (Domain.chosen v h.degree h.labels) (Domain.convert v h.degree h.labels)
  intro β Δ g u t ht
  exact Domain.receive (Γ := Δ) (q := fun i => q (g i)) (f := fun i => f (g i))
    (k := fun i => k (g i)) (d := fun i => d (g i)) (r := fun i => r (g i))
    (Word.weaken v u) (Word.weaken w u) (h.degree.weaken u)
    (Word.weaken h.labels u) (fun i => (t i).answer) ht

end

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
variable (a : DomainWire.Listed Γ d) (small : ∀ i l, 12 * (d i).parts.n l ≤ (q i).degree)
    (rev : Bool)

include h hx hy one a

theorem cutReady (hb : Num Γ (fun i => 2 ^ (q i).degree)) (j : ∀ i, Fin (k i))
    (hj : Num Γ (fun i => (j i).val))
    (strict : ∀ i, (Narrow.test (d i).parts (small i) (P i) rev (j i)).solutions
      (x i) (y i) ≠ Set.univ) :
    Ready Γ (fun i => ordered (f i)) (fun i => cut (d i) (b i) (c i) (x i) (y i)
      (small i) (P i) (one i) rev (j i) (strict i)) := by
  let Q := fun i => Narrow.test (d i).parts (small i) (P i) rev (j i)
  have v := union h.degree a (balancedMask h.degree a j hj small rev)
  have w := omittedMask h.degree a j hj small rev
  have hd := fun i => Narrow.balanced (d i).parts (small i) rev (j i)
  have pos := fun i => positive (b i) (Q i) (strict i)
  have keeps := fun i => (Q i).necessary (x i) (y i)
  cases rev
  · exact h.retainedReady x y hx hy hb v w hd (fun _ => linear _) (fun _ => linear _)
      pos strict keeps (fun i => forward (d i).parts _ (P i) (ZMod (p i)) (one i) (y i))
  have hf : Presented Γ (fun i => (P i).flip) b
      (fun i => (c i).map (opLinearEquiv (ZMod (p i))))
      (fun i => ordered (f i)) (fun i => (f i).localList) :=
    ⟨h.display.flip,h.faithful,h.top,h.degree,h.labels,h.action⟩
  exact hf.retainedReady x y hx hy hb v w hd (fun _ => linear _) (fun _ => linear _)
    pos strict keeps (fun i => backward (d i).parts _ (P i) (ZMod (p i)) (one i) (y i))

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
