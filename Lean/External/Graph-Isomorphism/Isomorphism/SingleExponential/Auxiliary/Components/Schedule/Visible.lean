module

public import GIMachine.Auxiliary.SingleExponential.Components.Schedule
public import Isomorphism.SingleExponential.Auxiliary.Components.Install
public import Isomorphism.SingleExponential.Auxiliary.Components.Packet
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# Physical access to an indexed family of movement requests

Each request is read in its own subgroup on the original letters.
The answers remain in stabilizer coordinates until consumed by the
caller. No products of unrelated generator lists are formed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation

namespace Schedule

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] {m : α → ℕ} {c : ℕ}
    {s : ∀ i, Schedule (p i) (G i) (m i) c}

structure Inputs (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (s : ∀ i, Schedule (p i) (G i) (m i) c) : Prop where
  count : Num Γ (fun i => (s i).n)
  get : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (s (e i)).n, Num Δ (fun i => (j i).val) →
      Read Δ (fun i => ((s (e i)).request (j i)).entry
        (q (e i)).D (q (e i)).π (q (e i)).inj)

structure Returned (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (s : ∀ i, Schedule (p i) (G i) (m i) c) (r : ∀ i, (s i).Replies) : Prop where
  get : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (s (e i)).n, Num Δ (fun i => (j i).val) →
      Word Δ (fun i => Solvable.reply
        ((q (e i)).u.comp ((s (e i)).request (j i)).K.subtype)
        ((r (e i)) (j i)).answer)

theorem Inputs.weaken (u : Inputs Γ q s) {e : β → α} (f : Inclusion Γ Δ e) :
    Inputs Δ (fun i => q (e i)) (fun i => s (e i)) where
  count := u.count.weaken f
  get g := u.get (e := e ∘ _) ⟨g.port ∘ f.port,fun j i =>
    (g.value (f.port j) i).trans (f.value j _)⟩

omit [∀ i, DecidableEq (G i)] in
theorem Returned.weaken {r : ∀ i, (s i).Replies} (u : Returned Γ q s r)
    {e : β → α} (f : Inclusion Γ Δ e) :
    Returned Δ (fun i => q (e i)) (fun i => s (e i)) (fun i => r (e i)) where
  get g := u.get (e := e ∘ _) ⟨g.port ∘ f.port,fun j i =>
    (g.value (f.port j) i).trans (f.value j _)⟩

end Schedule

end GI.RAM.Auxiliary.SingleExponential.Components
