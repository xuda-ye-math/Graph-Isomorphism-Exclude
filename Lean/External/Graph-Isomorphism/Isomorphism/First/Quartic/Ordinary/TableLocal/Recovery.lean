module

public import Isomorphism.First.Quartic.Ordinary.TableLocal.Returning

@[expose] public section

/-!
# Returning the exact answer to a local table question

First undo the short request's own renumbering. Only then pull back
along the split embedding and apply the final shortening in the
original action. Both shortenings are part of the specified answer.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

open GI.RAM.ShortRead GI.Tables

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Split (R i)}
    {w : ∀ i, Tables.Question (d i) (G i)}

namespace Visible

variable (h : Visible Γ R S w)

include h

theorem preimage (a : ∀ i, ((S i).rebase (w i)).Reply)
    (ha : Word Γ (fun i => Pullback.reply (liftedGroup (S i) (w i)).action (a i))) :
    Word Γ (fun i => Pullback.reply (initialGroup (R i) (w i)).action
      ((S i).pull (w i) (a i))) := by
  let b := fun i => (a i).getD ⟨[],1⟩
  let ψ := fun i => (liftedGroup (S i) (w i)).action
  let φ := fun i => (initialGroup (R i) (w i)).action
  obtain ⟨gs,rep⟩ := Pullback.parts ψ b h.newDegree (Pullback.content ψ a h.newDegree ha)
  have coset : Word Γ (fun i => Pullback.coset (φ i)
      ((b i).lift ((S i).read (w i)) [])) := by
    apply (Word.append (h.readList (fun i => (b i).generators) gs)
      (h.read (fun i => (b i).rep) rep)).congr
    intro i
    rw [GeneratorCoset.lift,List.append_nil]
    rfl
  apply (ha.iteTop ((Word.bit Γ true).append coset) (Word.bit Γ false)).congr
  intro i
  dsimp only [b]
  cases a i <;> rfl

theorem recover (z : ∀ i, ((S i).request (w i)).Reply)
    (valid : ∀ i, ((S i).request (w i)).Good (z i))
    (hz : Word Γ (fun i => ((S i).request (w i)).wireReply (z i))) :
    Word Γ (fun i => (w i).problem.response (oldBase (R i) (w i))
      ((S i).recover (w i) (z i))) := by
  let H := fun i => initialGroup (R i) (w i)
  let a := fun i => Table.recover (S i).head ((S i).rebase (w i)) (z i)
  have ha := TableRAM.returnWord (fun i => (S i).head) (fun i => (S i).rebase (w i))
    h.projectedShape z valid hz
  exact QuarticProjection.Cyclic.shorten (fun i => (H i).action)
    (fun i => (H i).injective) (fun i => Fibers.member (H i)) (fun i => Fibers.member_spec (H i))
    (fun i => (S i).pull (w i) (a i)) h.oldDegree (h.preimage a ha)

end Visible

end GI.Quartic.OrdinaryRAM.TableLocal

