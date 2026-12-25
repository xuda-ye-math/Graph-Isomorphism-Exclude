module

public import Isomorphism.LogSquared.LocalRAM.BothMoves
public import Isomorphism.First.Quartic.Ordinary.RowPull.Answer
public import Isomorphism.First.Quartic.Ordinary.RowPull.Projection
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Request

@[expose] public section

/-!
# Feeding the projected frame to the shared exit

The projected packet starts with the original measure. Removing that
prefix does not depend on the lengths of any variable fields after it.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First.Image
variable {α : Type} {Γ : Formula.Context α} {A I Y : α → Type}
    {D : ∀ i, Plan (A i) (I i) (Y i)}
    {code : ∀ i, Option (A i) → Bits} {final : ∀ i, Y i → Bits}

open GI.Quartic.OrdinaryRAM (visiblePacket)
open GI.LogSquared.Feedback

variable {δ : Type} {Λ : Context δ} {y : δ → Job} {e : α → δ}
    {g : ∀ i, A i → I i}

theorem of_packets (hy : Job.Reads Λ y) (inc : Inclusion Λ Γ e)
    (hd : ∀ i a, ((D i).target (g i a)).d = (y (e i)).d)
    (showPacket : ∀ {β : Type} (f : β → α) (a : ∀ i, A (f i)),
      Word (Γ.reindex f) (fun i => code (f i) (some (a i))) →
      let v := fun i => (D (f i)).target (g (f i) (a i))
      Num (Γ.reindex f) (fun i => (v i).m) ∧
      Word (Γ.reindex f) (fun i => Codec.nat.put (v i).m ++ visiblePacket (v i).F))
    (receive : ∀ {β : Type} (f : β → α) (a : ∀ i, A (f i)),
      Word (Γ.reindex f) (fun i => code (f i) (some (a i))) →
      ∀ r : ∀ i, ((D (f i)).target (g (f i) (a i))).j.Reply,
      Word (Γ.reindex f) (fun i => ((D (f i)).target (g (f i) (a i))).j.encodeReply (r i)) →
      Word (Γ.reindex f) (fun i => code (f i) ((D (f i)).pull (g (f i) (a i)) (r i)))) :
    Move Γ D code g := by
  intro β f a word r s good
  let v := fun i => (D (f i)).target (g (f i) (a i))
  obtain ⟨hm,hw⟩ := showPacket f a word
  have packet : Word (Γ.reindex f) (fun i => visiblePacket (v i).F) := by
    exact (hw.drop hm.put.length).congr fun i => List.drop_left
  have ex := Exit.run hy (Pass.restrict inc f) v (fun i => hd (f i) (a i)) hm packet r s good
  refine ex.finish ?_
  intro γ k hr
  exact receive (f ∘ k) (fun j => a (k j)) (word.reindex k) (fun j => r (k j)) hr

end Bilateral
end GI.LogSquared.Wide.Wire
end
