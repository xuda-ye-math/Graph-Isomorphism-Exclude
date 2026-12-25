module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Blocks

@[expose] public section

/-!
# A visible quotient action and its original point list

The parent labels are computed by the maximal partition machine.
They decide quotient equality after any context extension. The same
source representatives then give the block permutations and the
possibly repetitive base used by the kernel algorithm.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open GI.RAM.QuarticProjection.Listed

variable {α β : Type} {Γ : Formula.Context α} {t : α → Track}

namespace Observed

variable (h : Observed Γ t)
include h

theorem parent : Atom.Rename.Row Γ (fun i => (t i).parent) := by
  have hw : Word Γ (fun i => Codec.nat.put (Tables.BlockIndex.count (t i).relation) ++
      (Codec.nat.vector (t i).A.m).put (t i).parent) := by
    refine Align.service First.Maximal.program First.Maximal.fee First.Maximal.poly_fee ?_
      (h.orbit.size.put.append h.images)
    intro k i b hb u hl hh
    have hp := First.Maximal.run k (RightAction.ofPerm (t i).A.label) (t i).p.rows
      (t i).relation (t i).search u hl hh
    rw [RightAction.toPerm_ofPerm] at hp
    apply hp.mono
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    change (Codec.nat.put (t i).A.m ++ (Codec.nat.put ((t i).p.rows.map (t i).A.label).length ++
      ((t i).p.rows.map (t i).A.label).flatMap (Codec.permutation (t i).A.m).put)).length ≤ b at hb
    rw [List.length_append,List.length_append,Codec.nat_length,Codec.nat_length,List.length_map] at hb
    unfold Least.size
    unfold Labels.m at hb
    omega
  apply (hw.afterFields (Num.const _ 2)).congr
  intro i
  rw [Restrict.after_succ]
  exact Restrict.after_one _ _

theorem blocks : Numbered Γ (fun i => (t i).B) := by
  refine ⟨h.known.scene.degree,h.reps,?_⟩
  intro β Δ e r he g k hg hk
  have H := h.pull (Δ := Δ) e r he
  have hp := H.parent
  have hn := H.orbit
  apply (Anchor.equal
    (hp.read (i := fun z => (t (e z)).A.number ((t (e z)).A.point (g z))) (hn.number g hg))
    (hp.read (i := fun z => (t (e z)).A.number ((t (e z)).A.point (k z))) (hn.number k hk))).congr
  intro z
  exact congrArg bit (propext ((t (e z)).parent_eq _ _))

theorem generators : PermList Γ (fun i => (t i).p.rows.map (t i).B.label) :=
  h.blocks.convert.list (fun i => (t i).p.rows) h.known.internal_terminal

theorem points : Word Γ (fun i => Codec.nat.list.put
    ((t i).ys.map fun y => ((t i).B.number y).val)) := by
  apply (h.blocks.points (fun i => (t i).reps) h.reps).congr
  intro i
  rw [← (t i).classes,List.map_map]
  rfl

end Observed
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

