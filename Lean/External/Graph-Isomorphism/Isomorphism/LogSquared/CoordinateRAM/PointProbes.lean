module

public import Isomorphism.LogSquared.CoordinateRAM.PointAddress
public import Isomorphism.LogSquared.CoordinateRAM.PointMotion

@[expose] public section

/-! # From local row comparisons to the two observations of the chart action -/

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

theorem Lengths.pull (h : Lengths Γ x) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Lengths Δ (fun i => x (e i)) where
  count := h.count.weaken inc
  spans {_} {_} {f} j := h.spans (e := e ∘ f)
    ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩

structure Probes (Γ : Formula.Context α) (x : α → PointBoard) : Prop extends Lengths Γ x where
  equal : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ c d : ∀ i, (x (e i)).Cell, Located Δ (fun i => x (e i)) c →
    Located Δ (fun i => x (e i)) d →
    Num Δ (fun i => bit ((x (e i)).point (c i) = (x (e i)).point (d i)))
  shifted : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, Fin (x (e i)).s.length, Num Δ (fun i => (g i).val) →
    ∀ c d : ∀ i, (x (e i)).Cell, Located Δ (fun i => x (e i)) c →
    Located Δ (fun i => x (e i)) d →
    Num Δ (fun i => bit ((x (e i)).turn ((x (e i)).s.get (g i)) ((x (e i)).point (c i)) =
      (x (e i)).point (d i)))

theorem Probes.tests (h : Probes Γ x) : Tests Γ x where
  count := h.total
  equal := by
    let n := fun i => (x i).points.length
    let t := fun z : Σ i, Fin (n i) => n z.1
    let Δ := (Γ.bindFin n).bindFin t
    let e := fun z : Σ i, Fin (t i) => z.1.1
    have inc : Inclusion Γ Δ e := ⟨fun j => some (some j),fun _ _ => rfl⟩
    have l := h.toLengths.pull inc
    have a := l.locate (fun z => z.1.2) ((Num.finIndex Γ n).liftFin t)
    have b := l.locate Sigma.snd (Num.finIndex (Γ.bindFin n) t)
    apply (h.equal inc _ _ a b).congr
    intro z
    simp only [point_get,e]
  motion := by
    intro β Δ e inc g hg j k hj hk
    have l := h.toLengths.pull inc
    apply (h.shifted inc g hg _ _ (l.locate j hj) (l.locate k hk)).congr
    intro i
    simp only [point_get]

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
