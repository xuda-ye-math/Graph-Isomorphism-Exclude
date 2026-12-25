module

public import Isomorphism.LogSquared.ModelRAM.Covers

@[expose] public section

/-! # Computing the subgroup table in parent permutation coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Faithful.Enumeration

variable {G : Type} [Group G] [DecidableEq G] [Finite G]

theorem generated_rows (w : CoverTable G) (l : List G) (H : Subgroup G) (h : listGroup l = H) :
    (w.generate l H h).rows.map (fun x => x.val) = words l w.rows.length := by
  have inj : Function.Injective (fun x : H => x.val) := fun _ _ e => Subtype.ext e
  unfold CoverTable.generate restrictList
  dsimp only
  rw [← List.dedup_map_of_injective inj,List.map_map]
  change ((words l w.rows.length).attach.map Subtype.val).dedup = _
  rw [List.attach_map_subtype_val,List.dedup_eq_self.mpr (Enumeration.nodup ..)]

variable {d : α → Presentation}

theorem subgroup_rows (D : ∀ i, Subgroup (d i).G) (l : ∀ i, List (d i).G)
    (h : ∀ i, listGroup (l i) = D i)
    (n : Num Γ (fun i => (d i).n))
    (g : PermList Γ (fun i => (l i).map (d i).act)) :
    PermList Γ (fun i => ((d i).table.generate (l i) (D i) (h i)).rows.map
      fun x => (d i).act x.val) := by
  have t := QuarticProjection.enumerate (G := fun i => (d i).G)
    (n := fun i => (d i).n) (fun i => (d i).act) (fun i => (d i).faithful)
    n n (fun i => (d i).table.length.ge) l g
  apply Word.congr t
  intro i
  dsimp only
  rw [← generated_rows (d i).table (l i) (D i) (h i),List.map_map]
  rfl

end GI.LogSquared.Wide.Wire.ModelPlay
end
