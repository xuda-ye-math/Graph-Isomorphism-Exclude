module

public import Isomorphism.First.Enumeration.Projection.Inflation.Chief.Decode
public import Isomorphism.SingleExponential.Projection.Chief.SectionData
public import GITheory.Bound.SingleExponential.Scale
public import GIMachine.First.Image.Conditional
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Uniform order test for a perfect interval

Perform a bounded regular search up to the sparse threshold.
Only a successful search exposes an order and regular action.
When the list overflows, recognition uses the generator tables
and their component representatives directly.
-/

noncomputable section
namespace GI.RAM.QuarticProjection.SingleExponential.Chief

open GI.Faithful GI.Faithful.Layer GI.Simple GI.Tables.Fixed GI.SingleExponential
open GI.Enumeration.Inflation (orderPower)
open Formula First First.Image First.Affine.Chart
open GI.RAM.QuarticProjection.Inflation.Chief (View)
abbrev Case := GI.RAM.QuarticProjection.Inflation.Chief.Recovered.Case

variable {α : Type} {Γ : Context α}

theorem ready (x : α → Case) (h : SectionData Γ (fun i => (x i).context))
    (hd : Num Γ (fun i => (x i).d)) (hs : ∀ i, ¬ (x i).small) :
    Letters.Ready Γ (fun i => (x i).frame (hs i)) := by
  apply Letters.ready Locate.candidatesComputer _ (fun _ => rfl) (fun _ => rfl) h.size hd
  · apply Word.congr h.roots
    intro i
    exact congrArg (Codec.permutation _).list.put ((x i).frame_gens (hs i)).symm
  · apply Word.congr h.lower
    intro i
    exact congrArg (Codec.permutation _).list.put ((x i).frame_low (hs i)).symm

variable {x : α → Case}

structure Known (Γ : Context α) (x : α → Case) : Prop where
  view : SectionData Γ (fun i => (x i).context)
  degree : Num Γ (fun i => (x i).d)
  work : Num Γ (fun i => workScale (x i).d)

namespace Known

variable (h : Known Γ x)

theorem read (x : α → Case) (hn : Num Γ (fun i => (x i).t.J.degree))
    (hg : PermList Γ (fun i => (x i).t.J.cover.generators.map (x i).t.J.cover.group.subtype))
    (hl : First.Quartic.Inflation.Plan.Given Γ (fun i => (x i).B))
    (hu : First.Quartic.Inflation.Plan.Given Γ (fun i => (x i).U))
    (hd : Num Γ (fun i => (x i).d)) (hw : Num Γ (fun i => workScale (x i).d)) : Known Γ x :=
  ⟨SectionData.read (fun i => (x i).context) hn hl hu
    (First.Quartic.Inflation.Plan.full (J := fun i => (x i).t.J) hn hg),hd,hw⟩

include h

theorem size : Num Γ (fun i => (x i).t.J.degree) := h.view.size

theorem liftFin (n : α → ℕ) : Known (Γ.bindFin n) (fun z => x z.1) :=
  ⟨h.view.liftFin n, h.degree.liftFin n, h.work.liftFin n⟩

theorem reindex {β : Type} (e : β → α) : Known (Γ.reindex e) (fun z => x (e z)) :=
  ⟨h.view.pull e id (fun _ _ => rfl), h.degree.reindex e, h.work.reindex e⟩

theorem cutoff : Num Γ (fun i => requestScale (x i).d ^ sparseExponent orderPower 0) := by
  have hp : Num Γ (fun i => requestScale (x i).d) :=
    (Cap.capped (Cap.fixed_power h.work 64) (Cap.square h.degree)).congr
      (fun i => min_eq_right (request_le_work_pow ((by decide : 2 ≤ 5).trans (x i).hd)))
  exact Cap.fixed_power hp _

theorem test : Num Γ (fun i => bit (x i).small) :=
  Seed.sectionTest (fun i => (x i).context) (fun i => (x i).seed) h.view.size
    (Seed.relations _ h.view.lower) h.view.roots h.cutoff

theorem numbered (hs : ∀ i, (x i).small) : View Γ (fun i => (x i).context) :=
  ⟨h.view.size,h.view.lower,h.view.marker,h.view.roots,h.view.reps,
    Seed.sectionOrder (fun i => (x i).context) (fun i => (x i).seed) h.view.size
      (Seed.relations _ h.view.lower) h.view.roots h.cutoff hs⟩

theorem count : Num Γ (fun i => (x i).action.n) := by
  unfold Formula.Num
  apply cases_word (P := fun i => (x i).small) h.test
  · let e := @Subtype.val α (fun i => (x i).small)
    apply Num.congr ((h.reindex e).numbered (fun z => z.property)).count
    intro z
    dsimp only
    rw [(x z.val).small_action z.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬ (x i).small)
    have k := h.reindex e
    have r := ready _ k.view k.degree (fun z => z.property)
    have hn := (k.view.reps.count.congr (fun _ => List.length_map _)).mul r.count
    apply Num.congr hn
    intro z
    dsimp only
    rw [(x z.val).large_action z.property]
    rfl

end Known
end GI.RAM.QuarticProjection.SingleExponential.Chief
