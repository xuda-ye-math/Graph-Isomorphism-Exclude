module

public import Isomorphism.LogSquared.WideRAM.Short
public import GIReduce.Bound.LogSquared.Wide.Resolve
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-!
# A complete post-projection dialogue

An empty projection rejects immediately. In the other branch the
single exchange uses the original parameter, even if the top problem
was posed at a larger parameter.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {r : ∀ i, Short (D i)} (h : ∀ i, Admissible (r i) (d i))
    (f : ∀ i, ∀ x : AtDegree (d i) (r i).squareDegree, Reply x)

def exchange {n m : ℕ} (g : ∀ x : AtDegree n m, Reply x) (x : AtDegree n m) :=
  (true :: x.val.payload.encode,x.val.encodeReply (g x))

private theorem change_top {n m : ℕ} (p : Short m) (hp : Admissible p n)
    {a b : p.topQuestion.Reply} (t : p.topQuestion.Good a) (e : a = b) :
    ask p hp a t = ask p hp b (e ▸ t) := by
  subst b
  rfl

theorem projected (z : ∀ i, (r i).topQuestion.Reply)
    (hz : ∀ i, (r i).topQuestion.Good (z i))
    (hr : Word Γ (fun i => (r i).encode))
    (top : Word Γ (fun i => (r i).topReply (z i))) :
    Plays Γ (fun i => ((ask (r i) (h i) (z i) (hz i)).requests (f i)).map (exchange (f i)))
      (fun i => (r i).wireReply ((ask (r i) (h i) (z i) (hz i)).run (f i))) := by
  have empty := emptyBit (z := z) (fun i => (r i).topReply) top
    (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option empty
  · intro β e he
    have turn := Plays.done (Word.bit (Γ.reindex e) false)
    apply turn.congr
    · intro i
      rw [change_top _ _ (hz (e i)) (he i)]
      rfl
    intro i
    rw [change_top _ _ (hz (e i)) (he i)]
    rfl
  intro β e a he
  have good : ∀ i, (r (e i)).topQuestion.Good (some (a i)) := fun i => he i ▸ hz (e i)
  have data : Word (Γ.reindex e) (fun i => (r (e i)).topWire (a i)) := by
    apply ((top.reindex e).drop (Num.const _ 1)).congr
    intro i
    exact congrArg (fun w => ((r (e i)).topReply w).drop 1) (he i)
  let y := fun i => (⟨second (r (e i)) (h (e i)) (a i) (good i),rfl⟩ :
    AtDegree (d (e i)) (r (e i)).squareDegree)
  have step := Plays.ask ((Word.bit _ true).append
    (second_word (fun i => h (e i)) good (hr.reindex e) data))
    (fun i => (y i).val.encodeReply (f (e i) (y i)))
  apply (step.finish (v := fun i => (r (e i)).wireReply
    (restore (r (e i)) (h (e i)) (a i) (good i) (f (e i) (y i)))) ?_).congr
  · intro i
    rw [change_top _ _ (hz (e i)) (he i)]
    rfl
  · intro i
    rw [change_top _ _ (hz (e i)) (he i)]
    rfl
  intro γ t reply
  exact restored (fun i => h (e (t i))) (fun i => good (t i))
    ((hr.reindex e).reindex t) (data.reindex t) (v := fun i => f (e (t i)) (y (t i))) reply

end GI.LogSquared.Wide.Wire
end
