module

public import Isomorphism.First.Enumeration.Projection.Inflation.Chief.Decode
public import GIMachine.First.Image.Conditional
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Selecting numbered groups or natural letters from a visible order

The enumeration budget pays for a list of at most d! elements of the
simple group. We compare its order to the smaller recognition threshold
before choosing the domain of the diagonal test.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Chief.Recovered

open Formula First First.Image GI.Simple GI.Enumeration
open GI.Enumeration.Inflation (orderPower)

variable {α : Type} {Γ : Context α} {x : α → Case}

structure Known (Γ : Context α) (x : α → Case) : Prop where
  view : View Γ (fun i => (x i).context)
  degree : Num Γ (fun i => (x i).d)
  work : Num Γ (fun i => workScale (x i).d)

namespace Known

variable (h : Known Γ x)

theorem read (x : α → Case) (hn : Num Γ (fun i => (x i).t.J.degree))
    (hg : PermList Γ (fun i => (x i).t.J.cover.generators.map (x i).t.J.cover.group.subtype))
    (hl : First.Quartic.Inflation.Plan.Given Γ (fun i => (x i).B))
    (hu : First.Quartic.Inflation.Plan.Given Γ (fun i => (x i).U))
    (hd : Num Γ (fun i => (x i).d)) (hw : Num Γ (fun i => workScale (x i).d)) : Known Γ x :=
  ⟨View.read (fun i => (x i).context) hn hl hu
    (First.Quartic.Inflation.Plan.full (J := fun i => (x i).t.J) hn hg)
      hw (fun i => (x i).seed_le),hd,hw⟩

include h

theorem size : Num Γ (fun i => (x i).t.J.degree) := h.view.size

theorem liftFin (n : α → ℕ) : Known (Γ.bindFin n) (fun z => x z.1) :=
  ⟨h.view.liftFin n, h.degree.liftFin n, h.work.liftFin n⟩

theorem reindex {β : Type} (e : β → α) : Known (Γ.reindex e) (fun z => x (e z)) :=
  ⟨h.view.pull e id (fun _ _ => rfl), h.degree.reindex e, h.work.reindex e⟩

theorem test : Num Γ (fun i => bit (x i).small) := by
  have hp : Num Γ (fun i => requestScale (x i).d) :=
    (Cap.capped h.work (Cap.square h.degree)).congr
      (fun i => min_eq_right (request_le_work (x i).hd))
  let cut := Cap.fixed_power hp (sparseExponent orderPower 0)
  apply (h.view.order.iteLe cut (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  by_cases hs : (x i).small
  · exact (ite_eq_left hs).trans (bit_true hs).symm
  · exact (ite_eq_right hs).trans (bit_false hs).symm

theorem count : Num Γ (fun i => (x i).action.n) := by
  unfold Formula.Num
  apply cases_word (P := fun i => (x i).small) h.test
  · let e := @Subtype.val α (fun i => (x i).small)
    apply Num.congr (h.reindex e).view.count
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
end GI.RAM.QuarticProjection.Inflation.Chief.Recovered
