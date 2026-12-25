module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Source
public import Isomorphism.LogSquared.TupleRAM.PairActions
public import Isomorphism.LogSquared.ModelRAM.Covers

@[expose] public section

/-! # Access to a matrix in a lifted search context -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay RelativePowerPlay RelativeCosetPlay
variable {t : α → Tag} {d : α → Presentation} {u : α → Format} {m : α → ℕ}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

theorem coordinates (v : CoordinateTable Γ u m d r)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    CoordinateTable Δ (fun i => u (e i)) (fun i => m (e i))
      (fun i => d (e i)) (fun i => r (e i)) := by
  let w := v.space.field
  refine ⟨⟨⟨w.prime.weaken inc,w.degree.weaken inc,w.count.weaken inc⟩,
    v.space.dim.weaken inc,v.space.count.weaken inc⟩,?_⟩
  exact Word.weaken (Γ := Γ) (w := fun i => TuplePlay.pack (fun x => (u i).matrix ((r i).matrix x))
    (d i).rows) v.rows inc

theorem matrix_entry (v : CoordinateTable Γ u m d r) (j : ∀ i, Fin (d i).n)
    (h : Num Γ (fun i => (j i).val)) :
    Grid Γ u m (fun i => (r i).matrix ((d i).rows.get (j i))) :=
  v.rows.get j h

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
