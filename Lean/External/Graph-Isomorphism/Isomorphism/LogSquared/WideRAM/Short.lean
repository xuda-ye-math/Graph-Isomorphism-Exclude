module

public import Isomorphism.LogSquared.WideRAM.Square

@[expose] public section

/-!
# From a successful top projection to the restricted child and back

The pairing and restricted pullback are unchanged. Only the list
of generators passed to the child differs from the full square.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

variable {r : ∀ i, Short (D i)} (h : ∀ i, Admissible (r i) (d i))
    {z : ∀ i, GeneratorCoset (r i).Top} (hz : ∀ i, (r i).topQuestion.Good (some (z i)))
    (hr : Word Γ (fun i => (r i).encode)) (top : Word Γ (fun i => (r i).topWire (z i)))

include hr top

theorem second_word :
    Word Γ (fun i => (second (r i) (h i) (z i) (hz i)).payload.encode) := by
  obtain ⟨t,l⟩ := parseShort (r := r) hr
  have hs := shape (r := r) t l
  let u := fun i => (r i).second.prodMap (r i).second
  let a := fun i => (r i).paired (r i).computed (z i)
  let p := fun i => localPair (r i) (z i)
  have q : Word Γ (fun i => Pullback.coset (r i).square.action (p i)) :=
    (Diagonal.paired (r := r) (z := z) hr top).2.congr fun i =>
      Diagonal.compose (r i).square.action (u i) (a i)
  have diag := synchronized (fun i => (r i).onLocal) p hs.localDegree q
  exact request p (fun i => (r i).square) (fun i => second_class (r i) (h i) (z i) (hz i))
    (hs.localDegree.add hs.localDegree) q diag

theorem restored {v : ∀ i, (second (r i) (h i) (z i) (hz i)).Reply}
    (reply : Word Γ (fun i => (second (r i) (h i) (z i) (hz i)).encodeReply (v i))) :
    Word Γ (fun i => (r i).wireReply (restore (r i) (h i) (z i) (hz i) (v i))) := by
  let a := fun i => promote (localPair (r i) (z i)) (r i).square
    (second_class (r i) (h i) (z i) (hz i)) (v i)
  apply Diagonal.restored (r := r) (z := z) (v := a) hr top
  exact reply.congr fun i => congrArg (Payload.cosetCodec (r i).squareDegree).option.put
    (promote_word (localPair (r i) (z i)) (r i).square
      (second_class (r i) (h i) (z i) (hz i)) (v i)).symm

end GI.LogSquared.Wide.Wire
end
