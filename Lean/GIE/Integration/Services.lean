module

public import GIE.Backend.Ports
public import GIE.Slots.Leaf
import Integration.LogSquared.Exports
import Integration.LogSquared.Heavy
import Integration.LogSquared.StringProvider

@[expose] public section

/-!
# Register-preserving forms of GI's explicit and leaf services

Adapted from the GI library's Controller and AllVectors proofs. Keep
the block returned by Feedback.install before the final output move.
The same compiled matching program supports both services.
-/

namespace GIE

open GI GI.RAM GI.LogSquared GI.LogSquared.CoreRAM GI.LogSquared.Models
open GI.LogSquared.Wide.Wire GI.LogSquared.Wide.Wire.LeafPlay
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM.Regular.Layers

theorem stateful_pairs (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts)
    (k : ℕ) (render : RecoveryPlay.Renders)
    {l : ℕ} (S : Explicit.Wire.Service (l+1)) : Nonempty (Backend.Leaves l k) := by
  let d := fun u : Pair k => u.x.d
  let w := Pair.work (k := k) main cov pol
  let X (u : Pair k) : Deck :=
    ⟨d u,u.body,(u.solve main cov pol S).1,u.reply main cov pol S⟩
  have bound : Paid w d (fun u => (w u+2)^11) :=
    ((Paid.input _ _).add (Paid.const _ _ 2)).pow 11
  have price : Paid w d (Pair.price main cov pol S) := ⟨S.a,13*S.b,fun _ => le_rfl⟩
  have tape := tape_bound (X := X) (Pair.callCount main cov pol S k) bound price
    (Pair.questions main cov pol S) (Pair.child main cov pol S)
  have raw : Paid w d (fun u => u.body.length) :=
    (Paid.input _ _).mono (Pair.body_le main cov pol)
  have block := Feedback.install (X := X) (ok := fun y => ∃ u, X u = y)
    (Session.family_available d Pair.body (fun u => (u.solve main cov pol S).1)
      (Pair.reply main cov pol S) (fun z => Pair.play main cov pol S render (z := z)))
    (fun u => ⟨u,rfl⟩) raw tape price (Pair.child main cov pol S)
  obtain ⟨Q,a,b,run⟩ := block
  obtain ⟨c,e,h⟩ := (Pair.paid main cov pol render k).change_size a b
  exact ⟨⟨fun u => (u.solve main cov pol S).2, Pair.exactness main cov pol S,
    Q,c,e,fun u s hs hc => (run u s hs hc).mono (h u)⟩⟩

theorem backends (main : GI.CFSG) :
    Nonempty (Backend.Tables 38) ∧ Nonempty (Backend.Leaves 38 Slots.exponent) := by
  obtain ⟨_,_,win⟩ := Faithful.Window.HJ.provider
  have render : RecoveryPlay.Renders := native_renders main
  obtain ⟨_,⟨S⟩⟩ := LinearPlay.graph_and_child main native_covers native_polar win render
  exact ⟨⟨⟨fun z => (S.job z).solution main,fun z => (S.job z).complete main,
    S.block main⟩⟩, stateful_pairs main native_covers native_polar _ render (l := 38) S⟩

end GIE
