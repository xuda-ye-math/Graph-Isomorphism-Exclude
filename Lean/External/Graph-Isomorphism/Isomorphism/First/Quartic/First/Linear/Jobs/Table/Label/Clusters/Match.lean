module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Rebase
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Matched

@[expose] public section

/-!
# The first-fit assignment on a short fibre

Reconstruct exactly the greedy witness in the alignment packet.
The witness chooses which two cosets the local query will compare.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

open GI.RAM.First.Blocks GI.RAM.First.Blocks.Greedy

namespace Fibre

variable (z : Fibre)

abbrev grid := z.z.p.P.grid z.a z.z.padded z.u

abbrev instanceData := source z.raw
abbrev permutation := z.grid.find
abbrev matched := Greedy.reply z.instanceData z.permutation
abbrev filled (a : z.grid.Assignment) := Blocks.aligned z.D.base z.z.p.P z.a z.z.padded z.u a

theorem foundMatching : z.instanceData.result = z.permutation :=
  result_eq _ _ _ _ _

theorem witness (π : Perm z.q) (e : z.permutation = some π) :
    z.matched = true :: (z.filled (z.grid.success e)).encode := by
  rw [matched,e]
  rfl

end Fibre

variable {α : Type} {Γ : Context α} {z : α → Fibre}

namespace Enabled

variable (h : Enabled Γ z)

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

end Enabled

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

