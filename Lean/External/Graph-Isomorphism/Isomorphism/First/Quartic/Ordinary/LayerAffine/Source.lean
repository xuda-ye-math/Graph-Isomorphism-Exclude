module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Data
public import Isomorphism.First.Quartic.Ordinary.Layers.Engine
public import GIMachine.First.Image.Conditional
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Uniform data retained during the affine replay

The top permutation labels are supplied by the caller. They cannot be
inferred from the kernel alone. The enumeration work scale is used by the
bounded affine leaf and is independent of the local enumeration cap.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Quartic.Large.Linear

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Input}

structure Source (Γ : Formula.Context α) (x : α → Input) : Prop where
  data : Given Γ x
  scale : Num Γ (fun i => (Scales.mk (x i).d).W)
  work : Num Γ (fun i => Timing.work (x i).d)
  topDegree : Num Γ (fun i => (x i).F.degree)
  top : PermList Γ (fun i => (x i).j.cover.generators.map (x i).F.top)

theorem Source.weaken (h : Source Γ x) {e : β → α} (inc : Inclusion Γ Δ e) :
    Source Δ (fun i => x (e i)) :=
  ⟨⟨h.data.degree.weaken inc,h.data.measure.weaken inc,h.data.frame.weaken inc⟩,
    h.scale.weaken inc,h.work.weaken inc,h.topDegree.weaken inc,Word.weaken h.top inc⟩

theorem Source.reindex (h : Source Γ x) (e : β → α) : Source (Γ.reindex e) (fun i => x (e i)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem Source.engine (h : Source Γ x) : Engine.Given Γ (fun i => (x i).sample) .frame :=
  h.data.engine h.scale

theorem Source.size (h : Source Γ x) : Num Γ (fun i => (x i).sample.t.measure) :=
  (Num.const _ 16).add (Engine.single_packet (x := fun i => (x i).sample) h.engine.payload).length

theorem finish {u v tail : α → Bits} {l : α → List (Bits × Bits)}
    (h : Word Γ (fun i => event (Driver.frame (u i) ++ tail i) (l i)))
    (convert : ∀ {β : Type} (e : β → α), Word (Γ.reindex e) (fun i => u (e i)) →
      Word (Γ.reindex e) (fun i => v (e i))) :
    Word Γ (fun i => event (Driver.frame (v i) ++ tail i) (l i)) := by
  have done : Num Γ (fun i => bit (l i = [])) := by
    apply (h.iteTop (Word.const _ []) (Word.bit _ true)).length.congr
    intro i
    cases l i with
    | nil => rw [bit_true rfl]; rfl
    | cons => rw [bit_false (List.cons_ne_nil _ _)]; rfl
  apply cases_word (P := fun i => l i = []) done
  · let e := @Subtype.val α (fun i => l i = [])
    have received : Word (Γ.reindex e) (fun i => Driver.frame (u (e i)) ++ tail (e i)) := by
      apply ((h.reindex e).drop (Num.const _ 1)).congr
      intro i
      change (event _ (l (e i))).drop 1 = _
      rw [show l (e i) = [] from i.property]
      rfl
    obtain ⟨hw,ht⟩ := Fields.split received
    apply ((Word.bit _ false).append ((Fields.frame_word (convert e hw)).append ht)).congr
    intro i
    rw [i.property]
    rfl
  · let e := @Subtype.val α (fun i => l i ≠ [])
    apply (h.reindex e).congr
    intro i
    change event _ (l i.val) = event _ (l i.val)
    cases he : l i.val with
    | nil => exact (i.property he).elim
    | cons => rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
