module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Orbit
public import GIMachine.First.Align.Roster

@[expose] public section

/-!
# The ordered roster inside an orbit

The roster is the subsequence of the full list of factors having the
prescribed parent. Its entries are distinct, so the deduplication in
the definition of the position rank leaves the order unchanged.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

private theorem filterVal {X : Type} {p : X → Prop} [DecidablePred p] (l : List X) :
    (l.filterMap fun x => if h : p x then some (⟨x,h⟩ : Subtype p) else none).map Subtype.val =
      l.filter fun x => decide (p x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h,ih]

variable (u : Source) (a : u.Orbit)

abbrev Position := u.w.OrbitPosition u.s.gamma a
abbrev rank := u.w.positionRank u.s.gamma a
abbrev width := u.w.positionCount u.s.gamma a

def row (j : u.Position a) : u.w.Row := u.w.index j.val
def original (i : Fin (u.width a)) : u.w.Row := u.row a ((u.rank a).symm i)

def lookup (i : ℕ) : ℕ :=
  if h : i < u.w.points.length then (u.L.layer.parent ⟨i,h⟩).val else 0

theorem lookup_eq (i : u.w.Row) :
    u.lookup i.val = (u.L.layer.parent i).val := dite_eq_left i.isLt

theorem selected_eq :
    (u.w.positionList u.s.gamma a).map Subtype.val =
      u.w.points.filter fun i => decide (u.w.orbitOf u.s.gamma i = a) :=
  filterVal (p := fun i => u.w.orbitOf u.s.gamma i = a) u.w.points

theorem no_duplicates : (u.w.positionList u.s.gamma a).Nodup := by
  apply List.Nodup.of_map (fun j => j.val)
  rw [u.selected_eq]
  exact u.w.nodup.filter _

def roster := (u.w.positionList u.s.gamma a).dedup.map (fun j => (u.row a j).val)

private theorem allRows : u.w.points.map u.w.index = List.finRange u.w.points.length := by
  refine (congrArg (List.map u.w.index) (List.map_get_finRange u.w.points).symm).trans ?_
  rw [List.map_map]
  exact (List.map_congr_left (g := id) (fun i _ => u.w.index.apply_symm_apply i)).trans
    (List.map_id _)

theorem roster_eq :
    Align.points u.w.points.length u.lookup a.val = u.roster a := by
  rw [roster,List.dedup_eq_self.mpr (u.no_duplicates a),Align.points_filter,← u.allRows,
    List.filter_map,List.map_map]
  have h : (fun i => decide (u.lookup (u.w.index i).val = a.val)) =
      (fun i => decide (u.w.orbitOf u.s.gamma i = a)) := by
    funext i
    simp only [u.lookup_eq,Fin.val_inj]
    rfl
  simp only [Function.comp_def,h]
  rw [← u.selected_eq,List.map_map]
  rfl

theorem roster_length : (u.roster a).length = u.width a := List.length_map _

theorem roster_at (i : Fin (u.width a)) :
    Restrict.atIndex (u.roster a) i.val = (u.original a i).val := by
  let l := (u.w.positionList u.s.gamma a).dedup
  let f := fun j : u.Position a => (u.row a j).val
  change field (Codec.nat.put (l.map f).length ++ fields (l.map f)) (i.val+1) = f (l.get i)
  rw [field_succ,field_fields _ _ (by rw [List.length_map];exact i.isLt),List.getElem_map]
  rfl

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
