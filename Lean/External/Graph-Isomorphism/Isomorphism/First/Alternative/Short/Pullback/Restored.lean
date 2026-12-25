module

public import Isomorphism.First.Alternative.Short.Pullback.Finish
public import Isomorphism.First.Alternative.Short.Number.Shape
public import Isomorphism.First.Alternative.Short.Second.Wire

@[expose] public section

/-!
# Reading a local square reply in its numbered coordinates

The child acts through the range of the numbered local square.
Applying the inverse numbering and projecting back gives the same
word, including the success bit, every list entry and the representative.
-/

namespace GI.RAM.ShortRead.Pullback

open Formula GI.Faithful

theorem child {d : ℕ} (r : Short d) (z : GeneratorCoset r.Top)
    (b : (r.diagonalInput r.computed z).Reply) :
    (r.diagonalInput r.computed z).encodeReply b = reply r.square.action (r.square.recover b) :=
  congrArg (Payload.cosetCodec r.squareDegree).option.put (r.square.recover_numbered b).symm

variable {α : Type} {Γ : Context α} {d : α → ℕ} {r : ∀ a, Short (d a)}
    {z : ∀ a, GeneratorCoset (r a).Top}
    {v : ∀ a, ((r a).diagonalInput (r a).computed (z a)).Reply}

theorem restored (h : Shape Γ r)
    (hp : Word Γ (fun a => coset (Wreath.square (r a).onSource)
      ((r a).paired (r a).computed (z a))))
    (hq : Word Γ (fun a => coset
      ((r a).square.action.comp ((r a).second.prodMap (r a).second))
      ((r a).paired (r a).computed (z a))))
    (hv : Word Γ (fun a => ((r a).diagonalInput (r a).computed (z a)).encodeReply (v a))) :
    Word Γ (fun a => (r a).wireReply ((r a).restore (r a).computed (z a) (v a))) :=
  finish (G := fun a => (r a).Source) (H := fun a => (r a).Local)
    (fun a => (r a).onSource) (fun a => (r a).square.action)
    (fun a => (r a).onSource_injective) (fun a => (r a).square.injective)
    (fun a => (r a).second) (fun a => (r a).paired (r a).computed (z a))
    (fun a => (r a).square.recover (v a)) h.degree (h.localDegree.add h.localDegree)
    hp hq (hv.congr fun a => child (r a) (z a) (v a))

end GI.RAM.ShortRead.Pullback
