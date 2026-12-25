module

public import GITheory.Auxiliary.SingleExponential.Forest.Aligned

@[expose] public section

/-!
# Fibers of an aligned class

Take the union of the children with the same transported label in all
members. Disjointness of top domains and of siblings makes these unions
disjoint. Their common width is the total child width of the class.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree.Crown

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u : T.tops H)

def tile (i : T.children u.val) : Finset X :=
  Finset.univ.biUnion fun v : R.members u => (R.labels u v i).val

theorem mem_tile {i : T.children u.val} {x : X} :
    x ∈ R.tile u i ↔ ∃ v : R.members u, x ∈ (R.labels u v i).val := by
  simp [tile]

theorem tile_subset (v : R.members u) (i : T.children u.val) : (R.labels u v i).val ⊆ v.val :=
  (T.child.mp (R.labels u v i).property).2.1.1

theorem tile_top {v w : R.members u} {x : X} {i j : T.children u.val}
    (hx : x ∈ (R.labels u v i).val) (hy : x ∈ (R.labels u w j).val) : v = w := by
  by_contra he
  exact Finset.disjoint_left.mp (T.top_disjoint (R.member_top u v.property)
    (R.member_top u w.property) (fun h => he (Subtype.ext h)))
    (R.tile_subset u v i hx) (R.tile_subset u w j hy)

theorem size_tile (i : T.children u.val) : (R.tile u i).card = R.thickness u := by
  have hd : (↑(Finset.univ : Finset (R.members u)) : Set (R.members u)).PairwiseDisjoint
      (fun v => (R.labels u v i).val) :=
    fun _ _ _ _ h => Finset.disjoint_left.mpr (fun _ hx hy => h (R.tile_top u hx hy))
  rw [tile,Finset.card_biUnion hd,thickness,← Finset.sum_attach (R.members u) T.width]
  exact Finset.sum_congr rfl (fun v _ =>
    R.child_size (R.asTop u v) (R.labels u v i).property)

theorem tile_move (g : H) (i : T.children u.val) :
    regions X g.val (R.tile u i) = R.tile u ((R.project u g).val i) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,rfl⟩ := g.val.surjective x
    obtain ⟨v,hv⟩ := (R.mem_tile u).mp (move_mem.mp hx)
    exact (R.mem_tile u).mpr ⟨v,by rw [← R.aligned u v g i]; exact move_mem.mpr hv⟩
  rw [move_card,R.size_tile,R.size_tile]

theorem tile_disjoint (i j : T.children u.val) (h : i ≠ j) :
    Disjoint (R.tile u i) (R.tile u j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,hx⟩ := (R.mem_tile u).mp hx
  obtain ⟨w,hy⟩ := (R.mem_tile u).mp hy
  obtain rfl := R.tile_top u hx hy
  exact Finset.disjoint_left.mp (T.disjoint (R.labels u v i).property (R.labels u v j).property
    (fun e => h ((R.labels u v).injective (Subtype.ext e)))) hx hy

theorem tiles_cover : Finset.univ.biUnion (R.tile u) = R.area u := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v,hv⟩ := (R.mem_tile u).mp hx
    exact Finset.mem_biUnion.mpr ⟨_,v.property,R.tile_subset u v i hv⟩
  intro h
  obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp h
  let w : R.members u := ⟨v,hv⟩
  obtain ⟨c,hc,he⟩ := T.cover hx (T.active_large (T.mem_tops.mp (R.member_top u hv)).1)
  obtain ⟨i,hi⟩ := (R.labels u w).surjective ⟨c,hc⟩
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(R.mem_tile u).mpr ⟨w,by rw [hi]; exact he⟩⟩

def Thin : Prop := R.thickness u ^ 2 < (T.children u.val).card

def fibers (h : R.Thin u) : Fibers H (T.children u.val) where
  p := R.project u
  onto := R.project_onto u
  large := R.many u
  block := R.tile u
  occupied i := Finset.card_pos.mp (by rw [R.size_tile]; exact (R.width_pos u).trans_le (R.le_thickness u))
  separate := R.tile_disjoint u
  move := R.tile_move u
  narrow i := by
    rw [R.size_tile,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact sep_square _ _ h (le_trans (by decide : 4 ≤ 1024) (R.large u).1)

theorem fibers_domain (h : R.Thin u) : (R.fibers u h).domain = R.area u := R.tiles_cover u

end GI.Auxiliary.SingleExponential.Forest.Tree.Crown
