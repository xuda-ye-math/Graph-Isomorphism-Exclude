module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Descent

@[expose] public section

/-!
# Physical output of a layer test

A pass uses just a single bit. An exit must also realize the decision
at the current record for every prefix of the request log. The visit
on the other records does not matter for this local condition.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite

structure Report {α : Type} {c : ℕ} (f : Components.entries.Steps c) (Γ : Context α)
    (w : α → Site) (t : ∀ i, (w i).Prepared) (r : ∀ i, (t i).Ready)
    {P : α → Prop} (a : ∀ i, Trial ((t i).Decision (r i) c) (P i)) : Prop where
  progress : Num Γ (fun i => Layers.flag (a i))
  exit : ∀ v : ∀ i, (t i).Visit ((w i).Task c),
    (∀ i, a i = .stop (v i (r i))) → Dispatch f Γ w t v r

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}

theorem Dispatch.impossible {v : ∀ i, (t i).Visit ((w i).Task c)} (h : α → False) :
    Dispatch f Γ w t v r where
  advance := (Word.const _ []).congr fun i => (h i).elim
  final _ _ := by
    intro _ _ _ _
    exact (Word.const _ []).congr fun i => (h i).elim

namespace Report

variable {P Q : α → Prop} {a : ∀ i, Trial ((t i).Decision (r i) c) (P i)}
    {b : ∀ i, Trial ((t i).Decision (r i) c) (Q i)}

theorem transfer (run : Report f Γ w t r a)
    (eq : ∀ i, Layers.flag (a i) = Layers.flag (b i))
    (bad : ∀ i z, b i = .stop z → a i = .stop z) : Report f Γ w t r b :=
  ⟨run.progress.congr eq,fun v e => run.exit v fun i => bad i _ (e i)⟩

theorem branch (p : α → Prop) (hp : Num Γ (fun i => bit (p i)))
    (yes : Report f (Γ.reindex (@Subtype.val α p)) (fun i => w i.val)
      (fun i => t i.val) (fun i => r i.val) (P := fun i => P i.val) (fun i => a i.val))
    (no : Report f (Γ.reindex (@Subtype.val α fun i => ¬p i)) (fun i => w i.val)
      (fun i => t i.val) (fun i => r i.val) (P := fun i => P i.val) (fun i => a i.val)) :
    Report f Γ w t r a where
  progress := cases_word hp yes.progress no.progress
  exit v e := Dispatch.branch p hp
    (yes.exit (fun i => v i.val) (fun i => e i.val))
    (no.exit (fun i => v i.val) (fun i => e i.val))

theorem pass (h : ∀ i, ∃ p, a i = .pass p) : Report f Γ w t r a where
  progress := (Num.const Γ 1).congr fun i => by obtain ⟨_,e⟩ := h i; rw [e]; rfl
  exit _ e := Dispatch.impossible fun i => by
    obtain ⟨_,hi⟩ := h i
    cases hi.symm.trans (e i)

theorem stop (z : ∀ i, (t i).Decision (r i) c) (eq : ∀ i, a i = .stop (z i))
    (run : ∀ v : ∀ i, (t i).Visit ((w i).Task c), (∀ i, v i (r i) = z i) →
      Dispatch f Γ w t v r) : Report f Γ w t r a where
  progress := (Num.const Γ 0).congr fun i => by rw [eq i]; rfl
  exit v e := run v fun i => Trial.stop.inj ((e i).symm.trans (eq i))

theorem task (packet : Word Γ (fun i => (t i).packet (r i)))
    (z : ∀ i, (w i).Task c) (eq : ∀ i, a i = .stop (.inl (z i)))
    (run : Handles f Γ w z) : Report f Γ w t r a :=
  stop _ eq fun _ e => Dispatch.done packet z e run

theorem restart (y : ∀ i, (t i).Ready) (lt : ∀ i, (y i).1 < (r i).1)
    (eq : ∀ i, a i = .stop (.inr (.smaller (y i) (lt i))))
    (packet : Word Γ (fun i => (t i).packet (y i))) : Report f Γ w t r a :=
  stop _ eq fun _ e => Dispatch.restart y lt e packet

end Report
end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
