module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Pairs

@[expose] public section

/-!
# Fixed coordinates through the anchor stabilizer

On the stationary branch the entire outer action is trivial. Equality
of two local coordinates is therefore a single comparison of the two
anchor images. This avoids accessing the local group multiplication
table, which need not be part of the selection input.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open WreathAction

namespace Pass

variable (x : Pass) (st : x.move = none) (y : x.a.X)

abbrev coord := Selection.coordinate x.a.w x.ι x.rows (internal_generated _) x.a.d.points
  x.a.d.full st y

include st in
theorem stationary (g : x.J) : (x.a.w (x.ι g)).outer y = y :=
  Selection.all_fixed _ _ _ (internal_generated _) _ x.a.d.full st g y

theorem anchor_iff (g k : x.J) :
    x.a.R.action.act (x.a.R.anchor y) (x.ι g) =
      x.a.R.action.act (x.a.R.anchor y) (x.ι k) ↔ x.coord st y g = x.coord st y k := by
  let ρ := x.a.R.action
  let t := x.a.R.anchor y
  have he : ρ.act t (x.ι g) = ρ.act t (x.ι k) ↔ x.ι (g*k⁻¹) ∈ ρ.stabilizer t := by
    rw [RightAction.mem_stabilizer,map_mul,map_inv,ρ.act_mul]
    constructor
    · intro h
      rw [h,← ρ.act_mul,mul_inv_cancel,ρ.act_one]
    · intro h
      have he := congrArg (fun p => ρ.act p (x.ι k)) h
      simpa only [← ρ.act_mul,mul_assoc,inv_mul_cancel,mul_one] using he
  rw [he]
  change x.ι (g*k⁻¹) ∈ x.a.R.action.stabilizer (x.a.R.anchor y) ↔ _
  rw [← x.a.R.exact]
  change x.ι (g*k⁻¹) ∈ idle x.a.w y ↔ _
  rw [idle_iff,and_iff_right (x.stationary st y _)]
  change x.coord st y (g*k⁻¹) = 1 ↔ _
  rw [map_mul,map_inv,mul_inv_eq_one]

theorem coord_bound : Nat.card (x.coord st y).range ≤ x.a.cap := by
  have hm : (x.coord st y).range ≤ (localMap x.a.w y).range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨⟨x.ι g,x.stationary st y g⟩,rfl⟩
  let _ : Finite (localMap x.a.w y).range :=
    Finite.of_surjective _ (localMap x.a.w y).rangeRestrict_surjective
  exact (Subgroup.card_le_of_le hm).trans ((x.a.local_bound y).trans (le_max_right _ _))

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}

namespace Known

variable (h : Known Γ x)
include h

theorem compares (st : ∀ i, (x i).move = none)
    (y : ∀ i, (x i).a.X) (hy : Num Γ (fun i => ((x i).rank (y i)).val)) :
    Bounded.Compares Γ (fun i => (x i).jact) (fun i => (x i).coord (st i) (y i)) := by
  intro β Δ e r he g k hg hk
  have ht := at_anchor (fun i => (x i).a.d) (fun i => (x i).a.R) (fun i => (x i).a.v)
    h.scene.count h.scene.width (fun i => (x i).rank (y i)) hy h.scene.marks
    (Δ := Δ) e r he (fun z => (x (e z)).ι (g z)) (fun z => (x (e z)).ι (k z)) hg hk
  apply ht.congr
  intro z
  have eq : Ordered.slot (x (e z)).a.d ((x (e z)).rank (y (e z))) = y (e z) :=
    (x (e z)).rank.symm_apply_apply _
  simp only [eq]
  exact congrArg bit (propext ((x (e z)).anchor_iff _ _ _ _))

end Known
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

