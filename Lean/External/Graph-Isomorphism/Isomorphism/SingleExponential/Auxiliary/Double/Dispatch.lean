module

public import Isomorphism.SingleExponential.Auxiliary.Double.Start
public import Isomorphism.SingleExponential.Auxiliary.History.Packet

@[expose] public section

/-!
# Executing a single balanced-history decision

There are two distinct outputs. The loop always writes a record.
After its clock expires, the decision on the frozen record must also
serve the ordered request log. A true restart cannot occur there.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}

theorem Input.weaken (v : Input f Γ w d) {e : β → α} (g : Inclusion Γ Δ e) :
    Input f Δ (w ∘ e) (fun i => d (e i)) :=
  ⟨v.frame.pull e g.port g.value,v.masks.weaken g,v.site.weaken g⟩

namespace Prepared

attribute [local instance] GI.Auxiliary.Projection.Common.finite

structure Dispatch (f : Components.entries.Steps c) (Γ : Context α)
    (w : α → Site) (t : ∀ i, (w i).Prepared) (v : ∀ i, (t i).Visit ((w i).Task c))
    (r : ∀ i, (t i).Ready) : Prop where
  advance : Word Γ (fun i => (t i).packet ((t i).tick (v i) (r i)))
  final : ∀ z : ∀ i, (w i).Task c, (∀ i, (t i).instruction (v i) (r i) = some (z i)) →
    Handles f Γ w z

namespace Dispatch

variable {t : ∀ i, (w i).Prepared} {v : ∀ i, (t i).Visit ((w i).Task c)}
    {r : ∀ i, (t i).Ready}

theorem emit (packet : Word Γ (fun i => (t i).packet (r i)))
    (z : ∀ i, (w i).Task c)
    (eq : ∀ i, (t i).tick (v i) (r i) = r i ∧
      (t i).instruction (v i) (r i) = some (z i))
    (h : Handles f Γ w z) : Dispatch f Γ w t v r where
  advance := packet.congr fun i => congrArg (t i).packet (eq i).1.symm
  final _ ha := Components.congr h fun i =>
    congrArg Subtype.val (Option.some.inj ((eq i).2.symm.trans (ha i)))

theorem done (packet : Word Γ (fun i => (t i).packet (r i))) (z : ∀ i, (w i).Task c)
    (eq : ∀ i, v i (r i) = .inl (z i)) (h : Handles f Γ w z) :
    Dispatch f Γ w t v r :=
  emit packet z (fun i => (t i).returns (v i) (z i) (eq i)) h

theorem empty (packet : Word Γ (fun i => (t i).packet (r i)))
    (he : ∀ i, (t i).route.answer = ∅) (eq : ∀ i, v i (r i) = .inr (.empty (he i))) :
    Dispatch f Γ w t v r := by
  let a (i : α) := (w i).reject ((t i).route.cut.empty (he i))
  refine emit packet (fun i => (w i).terminal (a i))
    (fun i => (t i).rejects (v i) (he i) (eq i)) (handlesTerminal f a ?_)
  exact Word.const Γ (Codec.nat.put 0 ++ [false])

theorem proper (packet : Word Γ (fun i => (t i).packet (r i)))
    (a : ∀ i, (t i).route.Left ⊕ (t i).route.Right)
    (eq : ∀ i, v i (r i) = .inr (.proper (a i)))
    (h : Probe.Ready Γ w (fun i => (a i).elim (t i).route.first (t i).route.second)) :
    Dispatch f Γ w t v r :=
  emit packet _ (fun i => (t i).projects (v i) (a i) (eq i)) (h.handles f)

theorem restart (y : ∀ i, (t i).Ready) (lt : ∀ i, (y i).1 < (r i).1)
    (eq : ∀ i, v i (r i) = .inr (.smaller (y i) (lt i)))
    (packet : Word Γ (fun i => (t i).packet (y i))) :
    Dispatch f Γ w t v r where
  advance := packet.congr fun i => congrArg (t i).packet ((t i).restarts (v i) (eq i)).1.symm
  final z hz := by
    intro seen todo _ _
    apply (Word.const _ []).congr
    intro i
    exact ((Option.some_ne_none _) ((hz i).symm.trans ((t i).restarts (v i) (eq i)).2)).elim

end Dispatch
end Prepared
end GI.RAM.Auxiliary.SingleExponential.Double.Site
