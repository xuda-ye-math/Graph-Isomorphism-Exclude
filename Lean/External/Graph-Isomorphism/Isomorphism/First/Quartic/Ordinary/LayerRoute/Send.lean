module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Prepare
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Log

@[expose] public section

/-!
# Sending and restoring the two residual calls

An active equation keeps the original reply numbering. A confined
equation instead uses the top representation and pulls its reply
through the chosen lifts. Both operations preserve the unused suffix.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine (Data)
open GI.RAM.First.Quartic.Inflation.Affine.TopOnly (Tests Pulls preserves)
open GI.RAM.First.Quartic.Inflation.Affine.Probe (Computes)

variable {α : Type} {Γ : Formula.Context α} {k : ℕ}
    {v : α → Site} {q : ∀ a, Leaf (v a) k}
variable {l : ∀ a, Trace (v a) k}
    (s : LeafData Γ v q) (hl : ∀ a, (l a).follows (q a))
    (hw : Word Γ (fun a => (l a).input))
    (z : ∀ a, (q a).job.Shape) (w : ∀ a, PLift (Wide (v a) (q a)))
    (hz : ∀ a, (task (v a) (q a)).screen.out = .inr (z a,w a))

include s hl hw hz

theorem active_case (hn : ∀ a, ¬ (task (v a) (q a)).topOnly (v a).x.F) :
    Word Γ (fun a => (l a).output (q a)) := by
  let r := fun a => ask (v a) (q a) (w a).down (.active (z a) (hn a))
  have eq (a : α) := active (v a) (q a) (l a).answers (z a) (w a) (hz a) (hn a)
  apply forward hl hw r (fun a => (eq a).1)
  · have hshape : Word Γ (fun a => Jobs.shapeWord (z a)) := by
      apply (s.screened.drop (Num.const Γ 1)).congr
      intro a
      rw [hz a]
      cases z a <;> rfl
    exact (Word.const Γ [true]).append ((hshape.append s.measure.put).append s.packet)
  · intro β e h
    exact h.congr fun i => (eq (e i)).2.symm

set_option maxHeartbeats 620000 in
theorem top_case (pull : Pulls)
    (ht : ∀ a, (task (v a) (q a)).topOnly (v a).x.F) :
    Word Γ (fun a => (l a).output (q a)) := by
  let t := fun a => (task (v a) (q a)).through (v a).x.F (v a).x.ht (z a) (ht a)
  let r := fun a => ask (v a) (q a) (w a).down (.top (t a))
  have eq (a : α) := restricted (v a) (q a) (l a).answers (z a) (w a) (hz a) (ht a)
  apply forward hl hw r (fun a => (eq a).1)
  · have desc := preserves s.leaf (fun a => top (v a) (q a)) s.degree s.images t
    exact (Word.const Γ [false]).append (s.measure.put.append desc.write)
  · intro β e h
    have ans := pull (s.leaf.reindex e)
      (fun i => view (v (e i)) (q (e i)) (s.order (e i)))
      (fun i => top (v (e i)) (q (e i))) (s.degree.reindex e) (s.images.reindex e)
      (fun i => t (e i)) (fun _ _ => rfl) (fun i => (l (e i)).answers (r (e i))) h
    exact ans.congr fun i => (eq (e i)).2.symm

theorem remote (pull : Pulls) : Word Γ (fun a => (l a).output (q a)) := by
  let P := fun a => (task (v a) (q a)).topOnly (v a).x.F = true
  apply cases_word (P := P) s.test
  · let e := @Subtype.val α P
    exact top_case (s.reindex e) (l := fun i => l (e i)) (fun i => hl (e i))
      (hw.reindex e) (fun i => z (e i)) (fun i => w (e i)) (fun i => hz (e i)) pull
      (fun i => i.property)
  · let e := @Subtype.val α fun a => ¬ P a
    exact active_case (s.reindex e) (l := fun i => l (e i)) (fun i => hl (e i))
      (hw.reindex e) (fun i => z (e i)) (fun i => w (e i)) (fun i => hz (e i))
      (fun i => i.property)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
