module

public import Isomorphism.LogSquared.CoordinateRAM.PointCompare

@[expose] public section

/-! # Only compare local products on matching positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

inductive Indexed (Γ : Formula.Context α) (x : α → PointBoard) :
    (∀ i, (x i).A.ambient) → Prop
  | unit : Indexed Γ x (fun _ => 1)
  | generator (j : ∀ i, Fin (x i).s.length) (hj : Num Γ (fun i => (j i).val)) :
      Indexed Γ x (fun i => (x i).s.get (j i))

theorem Indexed.pull {g : ∀ i, (x i).A.ambient} (h : Indexed Γ x g)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Indexed Δ (fun i => x (e i)) (fun i => g (e i)) := by
  cases h with
  | unit => exact .unit
  | generator j hj => exact .generator (fun i => j (e i)) (hj.weaken inc)

structure LocalTests (Γ : Formula.Context α) (x : α → PointBoard) : Prop extends Lengths Γ x where
  outer : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g, Indexed Δ (fun i => x (e i)) g →
    ∀ j k : ∀ i, (x (e i)).Site, Num Δ (fun i => (j i).val) → Num Δ (fun i => (k i).val) →
    Num Δ (fun i => bit ((x (e i)).follows (g i) (j i) (k i)))
  localProduct : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g, Indexed Δ (fun i => x (e i)) g →
    ∀ c d : ∀ i, (x (e i)).Cell, Located Δ (fun i => x (e i)) c →
    Located Δ (fun i => x (e i)) d → (∀ i, (x (e i)).follows (g i) (c i).1 (d i).1) →
    Num Δ (fun i => bit ((x (e i)).multiplies (g i) (c i) (d i)))

namespace LocalTests
variable (h : LocalTests Γ x)
include h

theorem compare {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (g : ∀ i, (x (e i)).A.ambient) (hg : Indexed Δ (fun i => x (e i)) g)
    (c d : ∀ i, (x (e i)).Cell) (hc : Located Δ (fun i => x (e i)) c)
    (hd : Located Δ (fun i => x (e i)) d) :
    Num Δ (fun i => bit ((x (e i)).turn (g i) ((x (e i)).point (c i)) =
      (x (e i)).point (d i))) := by
  let P := fun i => (x (e i)).follows (g i) (c i).1 (d i).1
  let f := @Subtype.val β P
  have j : Inclusion Δ (Δ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  have a := h.outer inc g hg (fun i => (c i).1) (fun i => (d i).1) hc.site hd.site
  have b := h.localProduct (Δ := Δ.reindex f) (e := e ∘ f)
    ⟨inc.port,fun k i => inc.value k i.val⟩ _ (hg.pull j) _ _ (hc.pull j) (hd.pull j)
    (fun i => i.property)
  apply (guarded (P := P) (Q := fun i => (x (e i)).multiplies (g i) (c i) (d i)) a b).congr
  exact fun _ => congrArg bit (propext (check _ _ _ _).symm)

theorem probes : Probes Γ x where
  toLengths := h.toLengths
  equal inc c d hc hd := (h.compare inc _ .unit c d hc hd).congr fun i =>
    congrArg bit (propext (by rw [turn,RightAction.act_one]))
  shifted inc j hj := h.compare inc _ (.generator j hj)

end LocalTests
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
