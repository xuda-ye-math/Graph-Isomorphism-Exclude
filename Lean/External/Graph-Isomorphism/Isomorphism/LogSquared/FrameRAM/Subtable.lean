module

public import Isomorphism.LogSquared.FrameRAM.DescentEntry

@[expose] public section

/-! # Retain an embedded alphabet in the original order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open scoped _root_.Classical

namespace Subtable
variable {U V : Type} (f : U → V) (h : Function.Injective f) (v : CoverTable V)

def pre (y : V) : Option U :=
  if e : y ∈ Set.range f then some (Classical.choose e) else none

theorem image {y : V} {x : U} (e : pre f y = some x) : f x = y := by
  unfold pre at e
  split at e
  · next m => cases e; exact Classical.choose_spec m
  contradiction

include h in
theorem on_image (x : U) : pre f (f x) = some x := by
  have m : f x ∈ Set.range f := ⟨x,rfl⟩
  rw [pre,dite_eq_left m,h (Classical.choose_spec m)]

def table (h : Function.Injective f) : CoverTable U where
  rows := v.rows.filterMap (pre f)
  all x := List.mem_filterMap.mpr ⟨f x,v.all _,on_image f h x⟩
  unique := List.Nodup.filterMap (fun _ _ _ a b => (image f a).symm.trans (image f b)) v.unique

theorem expanded : (table f v h).rows.map f =
    v.rows.filter (fun y => decide (y ∈ Set.range f)) := by
  change (v.rows.filterMap (pre f)).map f = _
  induction v.rows with
  | nil => rfl
  | cons y l ih =>
    by_cases e : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := e
      simp [on_image f h,ih]
    have he : pre f y = none := by rw [pre,dite_eq_right e]
    simpa only [List.filterMap_cons,he,List.filter_cons,decide_eq_true_eq,
      ite_eq_right e] using ih

end Subtable

end GI.LogSquared.FrameRAM
end
