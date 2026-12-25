module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Situated

@[expose] public section

/-!
# Scanning the three omitted factors

The source and target checks are made in the common chart. The
index returned by this scan is the first non-free test, including
a full test with a proper coefficient kernel.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Moving

open GI.Position.Batches First.Affine.Chart


open GI.Position.BudgetTest Affine.Principal

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {u : α → ℕ} {ρ : ∀ i, RightAction (f i).K (Fin (u i))} {o : ∀ i, Fin (u i)}
variable {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Finite (V i)] [∀ i, Finite (C i)] [∀ i, Finite (K i)]
    {B : ∀ i, Coefficients (K i) ((ρ i).stabilizer (o i)) (C i)}

namespace Situated

variable
    {t : ∀ i, Fin (u i) → (f i).K} {l : ∀ i, List ((ρ i).stabilizer (o i))}
    {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {x y : ∀ i, Fin (u i) → V i}
    (h : Situated Γ t l P b c x y) {out : α → Bits}
include h

variable {d : ∀ i, Forest.Display (f i) (Fin 3)}
    (a : DomainWire.Listed Γ d) (rev : Bool)
include a

omit h [∀ i, Finite (V i)] [∀ i, Finite (C i)] [∀ i, Finite (K i)] in
theorem masks (hs : Num Γ (fun i => (q i).degree))
    (j : α → Fin 3) (hj : Num Γ (fun i => (j i).val)) :
    Domain Γ d (fun i => {j i}) ∧ Domain Γ d (fun i => {j i}ᶜ) := by
  have hk := DomainWire.Listed.count a
  have e : SetWord Γ (fun i => {j i}) := by
    apply SetWord.make hk
    apply (bit_eq_num (Num.finIndex Γ (fun _ => 3)) (hj.liftFin _)).congr
    intro z
    rw [Fin.val_inj,Finset.mem_singleton]
  exact ⟨union hs a e,union hs a (Double.Site.complement hk e)⟩

theorem scan :
    Num (Γ.bindFin fun _ => 3) (fun z => bit (¬ Centers.flat
      (Chart.centered (o z.1) (t z.1) (h.reach z.1)) (o z.1) (x z.1) (y z.1)
        (Centers.probe (d z.1).parts (P z.1) rev z.2))) := by
  let k := fun _ : α => 3
  let j : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have w := h.weaken j
  have v := (masks (d := fun z : Σ i, Fin (k i) => d z.1) (Word.liftFin a k)
    w.anchor.degree Sigma.snd (Num.finIndex Γ k)).1
  let H := fun i => (ρ i).stabilizer (o i)
  have u := original (d := fun z : Σ i, Fin (k i) => d z.1)
    (r := fun z => {z.2}) (fun z => l z.1) w.anchor.top w.anchor.degree w.anchor.labels v
  have checks := projectedChecks w.anchor w.routes w.reach (fun z => x z.1) (fun z => y z.1)
    w.one w.source w.target
    (fun z => Centers.field_kernel (d z.1).parts (H z.1) {z.2} (B z.1).σ)
    (fun z => Centers.gens (d z.1) (H z.1) (l z.1) (h.anchor.top z.1) {z.2})
    (fun z => Centers.gens_top (d z.1) (H z.1) (l z.1) (h.anchor.top z.1) {z.2}) u rev
  exact bit_not (checks.flat w.routes (fun z => o z.1) w.base)

theorem missed :
    Num Γ (fun i => bit (Centers.seek (d i).parts (P i)
      (Chart.centered (o i) (t i) (h.reach i)) (o i) (x i) (y i) rev = none)) := by
  apply (noneFin (p := fun i j => ¬ Centers.flat (Chart.centered (o i) (t i) (h.reach i))
    (o i) (x i) (y i) (Centers.probe (d i).parts (P i) rev j))
    (DomainWire.Listed.count a) (h.scan a rev)).congr
  intro i
  simp only [Centers.seek,List.find?_eq_none,List.mem_finRange,forall_const,decide_eq_true_eq]

theorem located (j : α → Fin 3)
    (e : ∀ i, Centers.seek (d i).parts (P i)
      (Chart.centered (o i) (t i) (h.reach i)) (o i) (x i) (y i) rev = some (j i)) :
    Num Γ (fun i => (j i).val) := by
  classical
  apply firstFin (p := fun i z => ¬ Centers.flat (Chart.centered (o i) (t i) (h.reach i))
    (o i) (x i) (y i) (Centers.probe (d i).parts (P i) rev z))
    (DomainWire.Listed.count a) (h.scan a rev) j
  · exact fun i => Centers.found _ _ _ _ _ _ (e i)
  intro i t lt
  obtain ⟨l,hl,_,miss⟩ := firstIndex (xs := List.finRange 3) (e i)
  have eq : l.val = (j i).val := by
    rw [List.get_eq_getElem,List.getElem_finRange] at hl
    exact congrArg Fin.val hl
  have u := miss (t.cast List.length_finRange.symm) (lt.trans_eq eq.symm)
  rw [List.get_eq_getElem,List.getElem_finRange] at u
  exact fun ht => u (decide_eq_true ht)

end Situated
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
