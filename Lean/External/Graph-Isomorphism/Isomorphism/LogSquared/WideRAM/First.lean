module

public import Isomorphism.LogSquared.WideRAM.Restriction
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# A complete port for a wide first-pass short question

Restriction changes the cover, but the numbered encoding of the
answer is unchanged when the parent forgets the subgroup inclusion.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers

section
variable {n m : ℕ} (r : Short m) (h : Admissible r n)

theorem read_wire (z : (first r h).Reply) :
    r.wireReply (read r h z) = (first r h).encodeReply z := by
  let U := numbered r.left r.right r.numbered
  apply congrArg (Payload.cosetCodec r.sourceDegree).option.put
  refine Eq.trans ?_ (U.recover_numbered z)
  change ((extend (joint r.left r.right) (U.recover z)).map
    (GeneratorCoset.project r.onSource)) = _
  unfold extend
  cases U.recover z with
  | none => rfl
  | some a =>
    simp only [Option.map_some,GeneratorCoset.project,List.map_map,Function.comp_def]
    rfl

end

variable {r : ∀ i, Short (D i)} (h : ∀ i, Admissible (r i) (d i))

theorem send (z : ∀ i, (first (r i) (h i)).Reply) (hw : Word Γ (fun i => (r i).encode)) :
    Plays Γ (fun i => [((first (r i) (h i)).payload.encode,
      (first (r i) (h i)).encodeReply (z i))])
      (fun i => (r i).wireReply (read (r i) (h i) (z i))) :=
  (Plays.ask (first_word h hw) (fun i => (first (r i) (h i)).encodeReply (z i))).congr
    (fun _ => rfl) (fun i => (read_wire (r i) (h i) (z i)).symm)

end GI.LogSquared.Wide.Wire
end
