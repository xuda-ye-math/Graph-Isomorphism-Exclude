module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Stops
public import Isomorphism.SingleExponential.Auxiliary.Operators.Decision

@[expose] public section

/-!
# Deciding the first useful mask

Evaluate the transfer and generator tests on every mask, together
with the dimension of the identity kernel. Read either the absence
of a useful probe or the exact first index in the scan order.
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
variable (a : DomainWire.Listed Γ d) (small : ∀ i l, 12 * (d i).parts.n l ≤ (q i).degree)
    (rev : Bool)

include h hx hy one

theorem useful (v : Domain Γ d (fun i => (r i)ᶜ)) :
    Num Γ (fun i => bit (¬ Narrow.flat
      ((P i).projected (linear ((d i).parts.block (r i)ᶜ)) rev) (x i) (y i))) :=
  bit_not (h.flat (fun _ => linear _) (fun i => (d i).gens (r i)ᶜ)
    (fun i => (d i).gens_top (r i)ᶜ) (Domain.original v h.degree h.labels) x y hx hy one rev)

include a

theorem scan :
    Num (Γ.bindFin k) (fun z => bit (¬ Narrow.flat
      (Narrow.test (d z.1).parts (small z.1) (P z.1) rev z.2) (x z.1) (y z.1))) := by
  let a' : DomainWire.Listed (Γ.bindFin k) (q := fun z => q z.1)
    (x := fun z => f z.1) (k := fun z => k z.1) (fun z => d z.1) := Word.liftFin a k
  have v := omittedMask (Γ := Γ.bindFin k) (q := fun z => q z.1)
    (f := fun z => f z.1) (k := fun z => k z.1) (d := fun z => d z.1)
    (h.degree.liftFin k) a' Sigma.snd (Num.finIndex Γ k) (fun z => small z.1) rev
  have e := useful (Γ := Γ.bindFin k) (q := fun z => q z.1)
    (f := fun z => f z.1) (k := fun z => k z.1) (d := fun z => d z.1)
    (r := fun z => Narrow.mask (d z.1).parts (small z.1) rev z.2)
    (P := fun z => P z.1) (b := fun z => b z.1) (c := fun z => c z.1)
    (K := fun z => K z.1) (C := fun z => C z.1) (V := fun z => V z.1)
    (p := fun z => p z.1) (m := fun z => m z.1) (n := fun z => n z.1)
    (h.liftFin k) (fun z => x z.1) (fun z => y z.1) (hx.liftFin k) (hy.liftFin k)
    (fun z => one z.1) rev v
  unfold Narrow.test
  exact e

theorem missed :
    Num Γ (fun i => bit (Narrow.seek (d i).parts (small i) (P i) (x i) (y i) rev = none)) := by
  apply (noneFin (p := fun i j => ¬ Narrow.flat
    (Narrow.test (d i).parts (small i) (P i) rev j) (x i) (y i))
    (DomainWire.Listed.count a) (h.scan x y hx hy one a small rev)).congr
  intro i
  simp only [Narrow.seek,List.find?_eq_none,List.mem_finRange,forall_const,decide_eq_true_eq]

theorem located (j : ∀ i, Fin (k i))
    (e : ∀ i, Narrow.seek (d i).parts (small i) (P i) (x i) (y i) rev = some (j i)) :
    Num Γ (fun i => (j i).val) := by
  classical
  apply firstFin (p := fun i t => ¬ Narrow.flat
    (Narrow.test (d i).parts (small i) (P i) rev t) (x i) (y i))
    (DomainWire.Listed.count a) (h.scan x y hx hy one a small rev) j
  · exact fun i => Narrow.found _ _ _ _ _ (e i)
  intro i t lt
  obtain ⟨l,hl,_,miss⟩ := firstIndex (xs := List.finRange (k i)) (e i)
  have eq : l.val = (j i).val := by
    rw [List.get_eq_getElem,List.getElem_finRange] at hl
    exact congrArg Fin.val hl
  have u := miss (t.cast List.length_finRange.symm) (lt.trans_eq eq.symm)
  rw [List.get_eq_getElem,List.getElem_finRange] at u
  exact fun ht => u (decide_eq_true ht)

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
