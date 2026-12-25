module

public import Isomorphism.LogSquared.LocalRAM.OneMove

@[expose] public section

/-! # The second projection uses the pulled-back first answer -/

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

variable (h : Controller Γ D code final) (z : ∀ i, Option (A i))
    (r : ∀ i, (D i).Replies) (t : ∀ i, I i → Script)

include h

theorem Controller.both {l : α → Script}
    (start : Plays Γ l (fun i => code i (z i)))
    (ok : ∀ i, ∀ q ∈ (D i).path (z i) (r i), Exit.Matches ((D i).target q) (r i q) (t i q)) :
    Plays Γ (fun i => l i ++ ((D i).path (z i) (r i)).flatMap (t i))
      (fun i => final i ((D i).result (z i) (r i))) := by
  let y := fun i => (D i).step (r i) (D i).first (z i)
  simp only [Plan.path,List.flatMap_append]
  refine start.bind ?_
  intro β f hz
  have first := h.one z r t h.left (fun i q hq => ok i q (List.mem_append_left _ hq)) f hz
  refine first.bind ?_
  intro γ k hy
  have second := h.one y r t h.right (fun i q hq => ok i q (List.mem_append_right _ hq))
    (f ∘ k) hy
  refine second.finish ?_
  intro δ j hu
  exact h.finish (f ∘ k ∘ j)
    (fun i => let a := f (k (j i)); (D a).step (r a) (D a).second (y a)) hu

theorem Controller.play {initial : ∀ i, Option (A i) → Script → Prop}
    (start : ∀ (z : ∀ i, Option (A i)) (l : α → Script), (∀ i, initial i (z i) (l i)) →
      Plays Γ l (fun i => code i (z i)))
    (a : ∀ i, Y i) (s : α → Script)
    (ok : ∀ i, (D i).Accepts (initial i) (a i) (s i)) :
    Plays Γ s (fun i => final i (a i)) := by
  choose z l hi r t valid answer log using ok
  exact (h.both z r t (start z l hi) valid).congr (fun i => (log i).symm)
    (fun i => congrArg (final i) (answer i).symm)

end Bilateral
end GI.LogSquared.Wide.Wire
end
