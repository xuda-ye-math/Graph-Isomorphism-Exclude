module

public import Isomorphism.LogSquared.PartitionRAM.Mapping

@[expose] public section

/-! # Recover the entire input of the canonical first traversal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Replay
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses Job Site Phase)

open GI.LogSquared.Replay.Assembly
variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

variable {α : Type} {Γ : Formula.Context α}
    (v : α → Visit) (h : ∀ i, S.source.Active (v i))
local notation "Y" => (fun i => task S (v i) (h i))

theorem initial (hp : Num Γ (fun i => scale (v i).d)) (hd : Num Γ (fun i => (v i).d))
    (hw : Word Γ (fun i => (v i).j.payload.encode)) :
    Job.Reads Γ Y := by
  let j := fun i => (v i).j
  let a := fun i => (v i).hd
  let b := fun i => (h i).size
  let r := fun i => Faithful.terminal (a i) (j i) (b i)
  have pk := promoted (x := j) a b hw
  have key := Promotion.labels (x := j) a b hw
  have gen := roots (x := j) a b hw
  obtain ⟨n,g,_⟩ := Wide.Wire.cover_data (j := fun i => (r i).promote.toInternal) pk
  exact ⟨hp,hd,pk,key,gen,topData (x := j) (t := r) n key g⟩

theorem send {β : Type} (g : β → α)
    (z : ∀ i, (task S (v (g i)) (h (g i))).Ask c w)
    (hw : Word (Γ.reindex g) (fun i =>
      ((task S (v (g i)) (h (g i))).pair S.proj S.f e (z i)).1)) :
    Word (Γ.reindex g) (fun i =>
      (S.middle (v (g i)) (target S (v (g i)) (h (g i)) (z i))).1) := by
  have r := (ShortRead.Second.read_question (r := fun i => (z i).val)
    (m := fun i => (task S (v (g i)) (h (g i))).j.measure) hw).2
  exact Wide.Wire.first_word (r := fun i => (z i).val)
    (fun i => (z i).property.classOK) r

end GI.LogSquared.PartitionRAM
end
