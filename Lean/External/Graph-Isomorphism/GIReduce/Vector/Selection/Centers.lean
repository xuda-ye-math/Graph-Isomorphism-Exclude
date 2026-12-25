module

public import GITheory.Vector.Selection.LayerWeight
public import GITheory.Table.Subset.Domain

@[expose] public section

/-!
# One numbered representative per orbit

Scan the original list and keep the last occurrence of each orbit.
All orbit rosters together contain exactly the original positions.
The numbering does not require ordering the elements of the group.
-/

namespace GI.Selection

variable {X Y : Type*} [DecidableEq Y] (f : X → Y)

def representatives : List X → List X
  | [] => []
  | x::xs => if f x ∈ xs.map f then representatives xs else x :: representatives xs

theorem representatives_map (xs : List X) :
    (representatives f xs).map f = (xs.map f).dedup := by
  induction xs with
  | nil => simp [representatives]
  | cons x xs ih =>
    rw [representatives,List.map_cons,List.dedup_cons]
    split <;> simp [*]

end GI.Selection

namespace GI.Selection

open GI.Tables GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] [Fintype X] (ρ : RightAction G X)
    (gs : List G) (hg : listGroup gs = ⊤) (dom : Domain X)

def tag (x : X) := (Roster.orbit ρ gs hg x).points.toFinset

theorem tag_mem (x y : X) : y ∈ tag ρ gs hg x ↔ ∃ g, ρ.act x g = y :=
  List.mem_toFinset.trans (Roster.image_iff ρ gs hg x y)

theorem tag_stable (x : X) (g : G) :
    (action ρ).act (tag ρ gs hg x) g = tag ρ gs hg x := by
  ext y
  rw [mem_act,tag_mem]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨h,rfl⟩ := (tag_mem _ _ _ _ _).mp hz
    exact ⟨_,ρ.act_mul x h g⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,(tag_mem _ _ _ _ _).mpr ⟨h*g⁻¹,rfl⟩,by rw [ρ.act_mul,ρ.inv_act]⟩

theorem tag_eq (x y : X) (hy : y ∈ tag ρ gs hg x) :
    tag ρ gs hg y = tag ρ gs hg x := by
  obtain ⟨g,rfl⟩ := (tag_mem _ _ _ _ _).mp hy
  ext z
  rw [tag_mem,tag_mem]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨_,ρ.act_mul x g h⟩
  · rintro ⟨h,rfl⟩
    exact ⟨g⁻¹*h,by rw [ρ.act_mul,ρ.act_inv]⟩

def centers := representatives (tag ρ gs hg) dom.points
abbrev Id := Fin (centers ρ gs hg dom).length
abbrev row (i : Id ρ gs hg dom) := Roster.orbit ρ gs hg ((centers ρ gs hg dom).get i)
def area (i : Id ρ gs hg dom) := (row ρ gs hg dom i).points.toFinset

theorem areas_injective : Function.Injective (area ρ gs hg dom) := by
  let f := tag ρ gs hg
  let l := centers ρ gs hg dom
  have h : (l.map f).Nodup := by rw [show l = representatives f dom.points from rfl,representatives_map]; exact List.nodup_dedup _
  intro i j he
  have hi : i.val < (l.map f).length := by rw [List.length_map]; exact i.isLt
  have hj : j.val < (l.map f).length := by rw [List.length_map]; exact j.isLt
  have hh : (l.map f)[i.val] = (l.map f)[j.val] := by rw [List.getElem_map,List.getElem_map]; exact he
  exact Fin.ext (h.getElem_inj_iff.mp hh)

theorem all_areas (x : X) : ∃ i, x ∈ area ρ gs hg dom i := by
  have h : tag ρ gs hg x ∈ (centers ρ gs hg dom).map (tag ρ gs hg) := by
    rw [centers,representatives_map,List.mem_dedup]
    exact List.mem_map_of_mem (dom.full x)
  obtain ⟨y,hy,he⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.get_of_mem hy
  refine ⟨i,?_⟩
  change x ∈ tag ρ gs hg _
  rw [he,tag_mem]
  exact ⟨1,ρ.act_one x⟩

end GI.Selection
