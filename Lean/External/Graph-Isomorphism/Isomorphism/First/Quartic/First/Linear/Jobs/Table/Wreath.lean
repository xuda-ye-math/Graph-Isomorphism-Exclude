module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Match
public import GIMachine.First.Wreath.Ask
public import GIMachine.First.Wreath.ProjectionWord

@[expose] public section

/-!
# Numbered wreath questions with no auxiliary group

The empty auxiliary domain does not change the numbered action. We
can therefore send the two input cosets in this representation and
recover the zeroth bottom coordinate of the returned wreath coset.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

theorem padded {G : Type} [Group G] {s d q : ℕ} (R : Numbered d s G)
    (a : GeneratorCoset (Wreath G (Fin q))) :
    Pullback.coset (Blocks.enlarged R q) (a.project (Blocks.includeBase d q G)) =
      Pullback.coset (Blocks.number R q) a := by
  erw [Blocks.action_eq]
  exact congrArg (Payload.cosetCodec (q+q*s)).put (Blocks.coset_eq R a)

theorem project {G : Type} [Group G] {s d : ℕ} (R : Numbered d s G)
    (w : WreathRequest d G) (a : w.overBase.Reply) :
    Blocks.recover s w.q
      (w.overBase.problem.response (addAuxiliary R w.overBase.extra) a) =
      Pullback.reply R.action ((w.projectAnswer a).map (Shared.project ⟨0,w.positive⟩)) := by
  change Blocks.recover s w.q
    (Meet.tag (a.map (GeneratorCoset.project (Blocks.enlarged R w.q)))) = _
  erw [Blocks.action_eq,Blocks.recover_eq R w.positive]
  cases a <;> rfl

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (w : ∀ i, WreathRequest (d i) (G i))
    (hs : Num Γ s) (hq : Num Γ (fun i => (w i).q))

include hs hq

theorem wreathPacket (gens : PermList Γ (fun i => (R i).gens.map (R i).action))
    (left : Word Γ (fun i => Pullback.coset (Blocks.number (R i) (w i).q) (w i).left))
    (right : Word Γ (fun i => Pullback.coset (Blocks.number (R i) (w i).q) (w i).right)) :
    Word Γ (fun i => (Ordinary.Table.request (R i) (w i).overBase).encode) :=
  requestWord R (fun i => (w i).overBase) ⟨hq,hs,Num.const _ 0⟩ gens (PermList.empty _)
    (left.congr (fun i => (padded (R i) (w i).left).symm))
    (right.congr (fun i => (padded (R i) (w i).right).symm))

theorem wreathRecover (a : ∀ i, (w i).overBase.Reply)
    (answer : Word Γ (fun i => (w i).overBase.problem.response
      (addAuxiliary (R i) (w i).overBase.extra) (a i))) :
    Word Γ (fun i => Pullback.reply (R i).action (shrink (R i)
      (((w i).projectAnswer (a i)).map (Shared.project ⟨0,(w i).positive⟩)))) := by
  have out := answer.iteTop ((Word.bit Γ true).append
    (Blocks.pull_word hs hq (Blocks.tail_word answer))) (Word.bit Γ false)
  apply shrinkWord R (fun i => ((w i).projectAnswer (a i)).map
    (Shared.project (⟨0,(w i).positive⟩ : Fin (w i).q))) hs
  exact out.congr (fun i => project (R i) (w i) (a i))

end GI.Quartic.TableRAM

