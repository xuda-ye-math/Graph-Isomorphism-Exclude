module

public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Table
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Dispatch

@[expose] public section

/-!
# Results of the full-projection path comparison

A path failure may be decided by a restriction, by an exact fixed
child, or by a translated table. On successful local tests a proper
family at the first endpoint is handed to the common-unit search.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

open Ideals Aggregate First.Quartic.Inflation

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {p m : α → ℕ} [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

inductive PathAnswer {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (m : ℕ)
  | cut (x : Nonfull q.goal)
  | selected (d : Hand) (A : q.DemandAt d) (paid : A.Paid (Fintype.card X) (m-1))
  | fixed (t : FixedCase q m)
  | board (b : Board q) (h : b.Price m)

namespace PathAnswer

def Physical (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (z : ∀ i, PathAnswer (q i) (m i)) : Prop :=
  ∀ Q : ∀ {β : Type}, (β → α) → Prop,
    (∀ {β : Type} (g : β → α) (P : β → Prop), Num (Γ.reindex g) (fun i => bit (P i)) →
      Q (g ∘ (@Subtype.val β P)) → Q (g ∘ (@Subtype.val β fun i => ¬P i)) → Q g) →
    (∀ {β : Type} (g : β → α) (x : ∀ i, Nonfull (q (g i)).goal),
      (∀ i, z (g i) = .cut (x i)) →
      Word (Γ.reindex g) (fun i => Solvable.reply (q (g i)).u (x i).answer) → Q g) →
    (∀ {β : Type} (g : β → α) (d : Hand) (A : ∀ i, (q (g i)).DemandAt d)
        (h : ∀ i, (A i).Paid (Fintype.card (X (g i))) (m (g i)-1)),
      (∀ i, z (g i) = .selected d (A i) (h i)) →
      Listed (Γ.reindex g) (fun i => q (g i)) d A → Q g) →
    (∀ {β : Type} (g : β → α) (t : ∀ i, FixedCase (q (g i)) (m (g i))),
      (∀ i, z (g i) = .fixed (t i)) →
      Read (Γ.reindex g) (fun i => (t i).B.entry (q (g i)).D (q (g i)).π
        (q (g i)).inj (q (g i)).gens (q (g i)).top) → Q g) →
    (∀ {β : Type} (g : β → α) (b : ∀ i, Board (q (g i)))
        (h : ∀ i, (b i).Price (m (g i))),
      (∀ i, z (g i) = .board (b i) (h i)) →
      Board.Visible (Γ.reindex g) (fun i => q (g i)) b → Q g) →
    Q id

namespace Physical

variable {z y : ∀ i, PathAnswer (q i) (m i)}

theorem congr (a : Physical Γ q z) (e : ∀ i, z i = y i) : Physical Γ q y :=
  funext e ▸ a

theorem cut (x : ∀ i, Nonfull (q i).goal)
    (h : Word Γ (fun i => Solvable.reply (q i).u (x i).answer)) :
    Physical Γ q (m := m) (fun i => .cut (x i)) :=
  fun _ _ k _ _ _ => k id x (fun _ => rfl) h

theorem selected (d : Hand) (A : ∀ i, (q i).DemandAt d)
    (h : ∀ i, (A i).Paid (Fintype.card (X i)) (m i-1))
    (v : Listed Γ q d A) :
    Physical Γ q (m := m) (fun i => .selected d (A i) (h i)) :=
  fun _ _ _ k _ _ => k id d A h (fun _ => rfl) v

theorem fixed (t : ∀ i, FixedCase (q i) (m i))
    (h : Read Γ (fun i => (t i).B.entry (q i).D (q i).π (q i).inj (q i).gens (q i).top)) :
    Physical Γ q (fun i => .fixed (t i)) :=
  fun _ _ _ _ k _ => k id t (fun _ => rfl) h

theorem board (b : ∀ i, Board (q i)) (h : ∀ i, (b i).Price (m i))
    (v : Board.Visible Γ q b) : Physical Γ q (fun i => .board (b i) (h i)) :=
  fun _ _ _ _ _ k => k id b h (fun _ => rfl) v

theorem branch (P : α → Prop) (h : Num Γ (fun i => bit (P i)))
    (yes : Physical (Γ.reindex (@Subtype.val α P)) (fun i => q i.val) (fun i => z i.val))
    (no : Physical (Γ.reindex (@Subtype.val α fun i => ¬P i))
      (fun i => q i.val) (fun i => z i.val)) :
    Physical Γ q z := by
  intro Q split stop select single many
  have sub (p : α → Prop)
      (k : Physical (Γ.reindex (@Subtype.val α p)) (fun i => q i.val) (fun i => z i.val)) :
      Q (@Subtype.val α p) := by
    let e := @Subtype.val α p
    exact k (fun g => Q (e ∘ g)) (fun g => split (e ∘ g))
      (fun g => stop (e ∘ g)) (fun g => select (e ∘ g))
      (fun g => single (e ∘ g)) (fun g => many (e ∘ g))
  exact split id P h (sub _ yes) (sub _ no)

end Physical
end PathAnswer

end GI.RAM.Auxiliary.SingleExponential.Components
