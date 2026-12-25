module

public import Isomorphism.LogSquared.LocalRAM.Screen

@[expose] public section

/-!
# Local obligations on the requests that actually occur

A policy relates one physical script to one answer. It may depend
on the original instance. It is not supplied as a table to the machine.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

open GI.Faithful

structure Policy where
  row : ∀ (u : StageInput) (b : Bool) (w : u.Pair),
    Option (u.Twin b w) → Script → Prop
  upper : ∀ (u : StageInput) (q : (u.stage true).Job), q.Reply → Script → Prop
  affine : ∀ (u : StageInput) (q : GI.LogSquared.Affine.Raw.Item u.F u.hd), q.Reply → Script → Prop

namespace Policy

variable (A : Policy) (u : StageInput)

def late : ∀ q : u.F.RawLateJob u.ht u.hd, q.Reply → Script → Prop
  | .layer (.rows w), r, s => A.row u true w r s
  | .layer .upper, r, s => A.upper u .upper r s
  | .layer (.paired w z), r, s => A.upper u (.paired w z) r s
  | .affine q, r, s => A.affine u q r s

def leg : ∀ q : u.F.RawRemaining u.ht u.hd, q.Reply → Script → Prop
  | .direct q, r, s => A.late u q r s
  | .rows w, r, s => A.row u false w r s
  | .double z q, r, s => A.late (u.double z) q r s

end Policy

def RowPlayer (Γ : Formula.Context α) (B : α → Policy) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ {x : β → StageInput}, Screen Δ x → ∀ (b : Bool) (w : ∀ i, (x i).Pair)
      (r : ∀ i, Option ((x i).Twin b (w i))) (s : β → Script),
      Word Δ (fun i => (x i).pair (w i)) →
      (∀ i, (B (g i)).row (x i) b (w i) (r i) (s i)) →
      Plays Δ s (fun i => Regular.Rows.reply ((x i).stage b) (w i) (r i))

def LatePlayer (Γ : Formula.Context α) (B : α → Policy) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ {x : β → StageInput}, Screen Δ x → ∀ (fee : β → ℕ)
      (f : ∀ i, (x i).F.RawLateAnswers (x i).ht (x i).hd)
      (s : ∀ i, (x i).F.RawLateJob (x i).ht (x i).hd → Script),
      (∀ i, ∀ q ∈ (Late.tree (x i) (fee i)).requests (f i),
        q.Good (f i q) ∧ (B (g i)).late (x i) q (f i q) (s i q)) →
      Plays Δ (fun i => Late.log (x i) (fee i) (f i) (s i))
        (fun i => Late.result (x i) (fee i) (f i))

def restrict {Δ : Formula.Context β} {g : β → α} (inc : Inclusion Γ Δ g)
    {δ : Type} (k : δ → β) : Inclusion Γ (Δ.reindex k) (g ∘ k) :=
  ⟨inc.port,fun i j => inc.value i (k j)⟩

end GI.LogSquared.Feedback.Pass
end
