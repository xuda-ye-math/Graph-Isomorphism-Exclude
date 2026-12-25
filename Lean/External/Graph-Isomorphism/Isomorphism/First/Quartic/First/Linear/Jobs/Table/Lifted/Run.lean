module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Diagonal

@[expose] public section

/-!
# Executing a projected table over the physical presentation

Only reached questions are passed to the projected port. On return,
the diagonal decoder uses the saved question and the physical reply.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {α β : Type} {Γ : Context α} {x : α → Channel}

def Ports (Γ : Context α) (x : α → Channel) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (addr : Γ.Key → Δ.Key),
    (∀ j b, Δ.val (addr j) b = Γ.val j (e b)) →
    ∀ w : ∀ i, (x (e i)).Ask, (∀ i, (x (e i)).reached (w i)) →
      Word Δ (fun i => (x (e i)).question (w i)) →
      Plays Δ (fun i => (x (e i)).script (w i)) (fun i => (x (e i)).response (w i))

theorem handles (sound : ∀ i, (x i).sound) (port : Ports Γ x) :
    Handles Γ (fun i => (x i).inner.session)
      (fun i => (x i).inner.session.used (x i).inner.plan) := by
  intro β Δ e addr he q active word
  let X := fun i => x (e i)
  let w := fun i => (X i).visible (sound (e i)) (q i) (active i)
  have reached := fun i => (X i).exposed (sound (e i)) (q i) (active i)
  have out := port e addr he w reached word
  refine (out.finish (v := fun i => (X i).inner.session.response (q i)) ?_).congr
    (fun i => ((X i).script_eq (sound (e i)) (q i) (active i)).symm) (fun _ => rfl)
  intro γ f response
  have h := Decoder.read (fun i => (X (f i)).R) (fun i => (q (f i)).val)
    (fun i => (X (f i)).μ) (fun i => (X (f i)).f (w (f i)))
    (fun i => sound _ _ (reached (f i))) (word.reindex f) response
  exact h.congr fun i => ((X (f i)).response_eq (sound _) (q (f i)) (active (f i))).symm

theorem run {work : ℕ → ℕ} (compute : ComputesAt work) (degree : Num Γ (fun i => (x i).d))
    (scale : Num Γ (fun i => work (x i).d))
    (input : Word Γ (fun i => ((x i).t.packet (x i).R).encode))
    (sound : ∀ i, (x i).sound) (port : Ports Γ x) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) :=
  (compute (fun i => (x i).inner) degree scale input
    (fun i => (x i).valid (sound i)) (handles sound port)).congr
      (fun i => (x i).log_eq.symm) (fun i => (x i).answer_eq.symm)

end GI.Quartic.TableRAM.Lifted
