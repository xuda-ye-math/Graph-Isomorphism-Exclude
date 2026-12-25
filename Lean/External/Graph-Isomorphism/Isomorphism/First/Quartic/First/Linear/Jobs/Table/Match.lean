module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Focus
public import GIMachine.First.Wreath.Greedy.Program

@[expose] public section

/-!
# First-fit matching on the transported child grid

The visible permutation is the one found by the original grid search.
An unsuccessful search returns the absent bit, with no candidate
copied onto the output wire.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First.Blocks GI.RAM.First.Blocks.Greedy
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Focus

variable {x : Session} (z : Focus x)

abbrev instanceData := source z.raw
abbrev permutation := z.grid.find
abbrev matched := Greedy.reply z.instanceData z.permutation
abbrev filled (a : z.grid.Assignment) := aligned x.R z.p z.a z.c z.u a

theorem foundMatching : z.instanceData.result = z.permutation :=
  result_eq _ _ _ _ _

theorem witness (π : Perm z.q) (e : z.permutation = some π) :
    z.matched = true :: (z.filled (z.grid.success e)).encode := by
  rw [matched,e]
  rfl

end Focus

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

namespace Selected

variable (h : Selected Γ x z)

include h

theorem matched : Word Γ (fun i => (z i).matched) := by
  let v := fun i => (z i).instanceData
  have w : Word Γ (fun i => (v i).wire) := h.raw
  have front := leading_word w
  have body := body_word w
  have t := walk_word w
  apply (t.iteTop ((Word.bit Γ true).append
    (front.append ((current_word t).append body))) (Word.bit _ false)).congr
  intro i
  exact (emitReply_eq (v i)).trans (congrArg (Greedy.reply (v i)) (z i).foundMatching)

theorem missing : Num Γ (fun i => First.Image.bit ((z i).permutation = none)) :=
  emptyBit (z := fun i => (z i).permutation) (fun i => Greedy.reply (z i).instanceData)
    h.matched (fun _ => rfl) (fun _ _ => rfl)

theorem filled (π : ∀ i, Perm (z i).q) (e : ∀ i, (z i).permutation = some (π i)) :
    Word Γ (fun i => ((z i).filled ((z i).grid.success (e i))).encode) := by
  apply (h.matched.drop (Num.const Γ 1)).congr
  intro i
  rw [(z i).witness (π i) (e i)]
  rfl

end Selected
end GI.Quartic.TableRAM

