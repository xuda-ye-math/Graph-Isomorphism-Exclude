module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Select

@[expose] public section

/-!
# Eliminating a physical selection

The consumer may split its context only by an observable bit.
At a terminal branch it receives either a non-full label coset
or an explicit transitive family with its price proof.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)] {m : α → ℕ}

def Dispatched (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (z : ∀ i, (q i).Selection (m i)) : Prop :=
  ∀ Q : ∀ {β : Type}, (β → α) → Prop,
    (∀ {β : Type} (g : β → α) (P : β → Prop), Num (Γ.reindex g) (fun i => bit (P i)) →
      Q (g ∘ (@Subtype.val β P)) → Q (g ∘ (@Subtype.val β fun i => ¬P i)) → Q g) →
    (∀ {β : Type} (g : β → α) (x : ∀ i, Nonfull (q (g i)).goal),
      (∀ i, z (g i) = .cut (x i)) →
      Word (Γ.reindex g) (fun i => Solvable.reply (q (g i)).u (x i).answer) → Q g) →
    (∀ {β : Type} (g : β → α) (d : Hand) (A : ∀ i, (q (g i)).DemandAt d)
        (h : ∀ i, (A i).Paid (Fintype.card (X (g i))) (m (g i))),
      (∀ i, z (g i) = .selected d (A i) (h i)) →
      Listed (Γ.reindex g) (fun i => q (g i)) d A → Q g) →
    Q id

namespace Dispatched

variable {z t : ∀ i, (q i).Selection (m i)}

theorem congr (h : Dispatched Γ q z) (e : ∀ i, z i = t i) : Dispatched Γ q t :=
  funext e ▸ h

theorem cut (x : ∀ i, Nonfull (q i).goal)
    (h : Word Γ (fun i => Solvable.reply (q i).u (x i).answer)) :
    Dispatched Γ q (m := m) (fun i => .cut (x i)) :=
  fun _ _ r _ => r id x (fun _ => rfl) h

theorem selected (d : Hand) (A : ∀ i, (q i).DemandAt d)
    (h : ∀ i, (A i).Paid (Fintype.card (X i)) (m i)) (k : Listed Γ q d A) :
    Dispatched Γ q (fun i => .selected d (A i) (h i)) :=
  fun _ _ _ r => r id d A h (fun _ => rfl) k

theorem branch (P : α → Prop) (h : Num Γ (fun i => bit (P i)))
    (left : Dispatched (Γ.reindex (@Subtype.val α P)) (fun i => q i.val) (fun i => z i.val))
    (right : Dispatched (Γ.reindex (@Subtype.val α fun i => ¬P i))
      (fun i => q i.val) (fun i => z i.val)) :
    Dispatched Γ q z := by
  intro Q split reject success
  have sub (p : α → Prop)
      (k : Dispatched (Γ.reindex (@Subtype.val α p)) (fun i => q i.val) (fun i => z i.val)) :
      Q (@Subtype.val α p) := by
    let e := @Subtype.val α p
    exact k (fun g => Q (e ∘ g)) (fun g => split (e ∘ g))
      (fun g => reject (e ∘ g)) (fun g => success (e ∘ g))
  exact split id P h (sub _ left) (sub _ right)

end Dispatched

end GI.RAM.Auxiliary.SingleExponential.Components
