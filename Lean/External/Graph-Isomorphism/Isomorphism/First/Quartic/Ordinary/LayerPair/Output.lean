module

public import Isomorphism.First.Quartic.Ordinary.LayerPair.Pack
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Correlation
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs
public import Isomorphism.First.Alternative.Short.Compress.Reply

@[expose] public section

/-!
# The second pullback and the output of a layer

Read the upper reply through the numbering of the fiber, shorten it
and recover its intersection with the diagonal. Finally undo the common
translation on both coordinates and encode the optional answer.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Pair

noncomputable section

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

open GI.RAM.ShortRead GI.Faithful.Layer

theorem shrink (hx : Given Γ x) (r : ∀ i, Option (GeneratorCoset (x i).F.Fiber))
    (hr : Word Γ (fun i => Pullback.reply (x i).F.fiberAction (r i))) :
    Word Γ (fun i => Pullback.reply (x i).F.fiberAction
      (Tables.shrink (x i).F.numberedFiber (r i))) :=
  QuarticProjection.Cyclic.shorten (fun i => (x i).F.fiberAction)
    (fun i => (x i).F.fiber_faithful) (fun i => Tables.Fibers.member (x i).F.numberedFiber)
    (fun i => Tables.Fibers.member_spec (x i).F.numberedFiber) r (hx.size.add hx.size) hr

theorem pullReply (hx : Given Γ x) (B : ∀ i, Slice (x i).j.base)
    (hs : Word Γ (fun i => (B i).generatorBits))
    (hl : ∀ i, (x i).j.cover.denominator ≤ (B i).group)
    (hk : ∀ i, (B i).group ≤ (x i).F.kernel)
    (z : ∀ i, GeneratorCoset (x i).F.Fiber)
    (hz : Word Γ (fun i => Pullback.coset (x i).F.fiberAction (z i)))
    (r : ∀ i, ((x i).F.pairedRequest (B i) (hl i) (hk i) (z i)).Reply)
    (hr : Word Γ (fun i =>
      ((x i).F.pairedRequest (B i) (hl i) (hk i) (z i)).encodeReply (r i))) :
    Word Γ (fun i => Pullback.reply (x i).F.fiberAction
      ((x i).F.pullReply (B i) (hl i) (hk i) (z i) (r i))) := by
  let u := fun i => (x i).F.fiberAction
  have hn := hx.size.add hx.size
  have recovered : Word Γ (fun i => Pullback.reply (u i) ((x i).F.pairedRecover (r i))) :=
    hr.congr fun i => congrArg (GI.Faithful.Payload.cosetCodec _).option.put
      ((x i).F.numberedFiber.recover_numbered (r i)).symm
  let a := fun i => Tables.shrink (x i).F.numberedFiber ((x i).F.pairedRecover (r i))
  have ha : Word Γ (fun i => Pullback.reply (u i) (a i)) :=
    shrink hx (fun i => (x i).F.pairedRecover (r i)) recovered
  let y := fun i => (a i).getD ⟨[],1⟩
  let g := fun i => (x i).F.pairedRels (B i) (hk i)
  let d := fun i => (x i).F.diagonalCoset
  let l := fun i => Adjust.liftPair (g i) (z i) (d i) (RightAction.ofPerm (u i))
    (List.finRange ((x i).j.degree+(x i).j.degree)) (y i)
  have lifted := QuarticProjection.Wide.Joint.liftPair u (fun i => (x i).F.fiber_faithful)
    g hn (pairedRels hx B hs hk) z d y hz (diagonal hx) (Pullback.content u a hn ha)
  have first : Word Γ (fun i =>
      Pullback.coset (u i) ((x i).F.pullPair (B i) (hk i) (z i) (y i))) :=
    Pullback.first u l hn lifted
  apply shrink hx (fun i => (a i).map ((x i).F.pullPair (B i) (hk i) (z i)))
  apply (ha.iteTop ((Word.bit Γ true).append first) (Word.bit Γ false)).congr
  intro i
  dsimp only [y]
  cases a i <;> rfl

theorem undo (hx : Given Γ x)
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i)))
    (t : ∀ i, Option (GeneratorCoset (x i).F.Fiber))
    (ht : Word Γ (fun i => Pullback.reply (x i).F.fiberAction (t i))) :
    Word Γ (fun i => (x i).answer ((t i).map
      (translateAlong (x i).F.Fiber.subtype ((w i).rep.1,(w i).rep.1)))) := by
  let g := fun i => (t i).getD ⟨[],1⟩
  have raw := unpacked hx g (Pullback.content (fun i => (x i).F.fiberAction) t
    (hx.size.add hx.size) ht)
  obtain ⟨hg,hr⟩ := coordinates hx (fun i => (g i).project (x i).F.Fiber.subtype) raw
  have p := (coordinates hx w hw).2.left
  have htwo : Scan.Record Γ (fun i => ((w i).rep.1.val,(w i).rep.1.val)) := ⟨p,p⟩
  have placed : Word Γ (fun i => (x i).pair (translateAlong (x i).F.Fiber.subtype
      ((w i).rep.1,(w i).rep.1) (g i))) :=
    Word.append hg (hr.mul htwo hx.size hx.size).word
  apply (ht.iteTop ((Word.bit Γ true).append placed) (Word.bit Γ false)).congr
  intro i
  dsimp only [g]
  cases t i <;> rfl

theorem output (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m) (b : Bool)
    (hs : Word Γ (fun i => ((x i).stage b).slice.generatorBits))
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i)))
    (z : ∀ i, GeneratorCoset (((x i).stage b).G (w i) × ((x i).stage b).G (w i)))
    (hz : Word Γ (fun i => Rows.reply ((x i).stage b) (w i) (some (z i))))
    (r : ∀ i, (((x i).stage b).secondRequest (w i) (z i)).Reply)
    (hr : Word Γ (fun i => (((x i).stage b).secondRequest (w i) (z i)).encodeReply (r i))) :
    Word Γ (fun i => (x i).answer (((x i).stage b).output (w i) (z i) (r i))) := by
  let s := fun i => (x i).stage b
  let v := fun i => (s i).pack (w i) (z i)
  have hv := packed hx v (pack hx hm b hs w hw z hz)
  apply undo hx w hw (fun i => (s i).restricted (w i) (z i) (r i))
  exact pullReply hx (fun i => (s i).slice) hs (fun i => (s i).full)
    (fun i => (s i).inside) v hv r hr

end

end GI.Quartic.OrdinaryRAM.Regular.Layers.Pair
