module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Order.Rosters
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Accounting

@[expose] public section

/-!
# The original point order persists through every recursive restriction
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Order

open Formula Image GI.Faithful GI.Position.Batches GI.Position.Batches.Mixed
open GI.Vector.Coordinates

open GI.Position.Equalizer Local

theorem numbered {P : Type} [Fintype P] [DecidableEq P] (d : Tables.Subset.Domain P) :
    d.points.map (Ordered.number d) = List.finRange (Fintype.card P) := by
  rw [← Ordered.listing d,List.map_map]
  exact (List.map_congr_left fun _ _ => (Ordered.number d).apply_symm_apply _).trans (List.map_id _)

def HasOrder (a : Task) :=
  a.N.R.domain.points.map a.S.v = List.finRange a.S.b

theorem step {a b : Task} (h : HasOrder a) (hb : b ∈ a.children) : HasOrder b := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
  rw [CoverRule.children_eq] at hw
  obtain ⟨i,q,hq,he⟩ := a.S.rule.recipe.child_mem a.S.ops a.S.e a.S.ht a.z w hw
  change w.val.R.domain.points.map a.S.v = _
  rw [he]
  exact h

theorem visit {mail : Task → Bits} {r a : Task} (h : HasOrder r)
    (v : (machine mail).Visit r a) : HasOrder a := by
  induction v with
  | root => exact h
  | child _ hy ih =>
    simp only [machine] at hy
    exact step ih hy

theorem points_count {a : Task} (h : HasOrder a) :
    a.N.R.domain.points.length = a.S.b := by
  have e := congrArg List.length h
  rw [List.length_map,List.length_finRange] at e
  exact e
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Order

