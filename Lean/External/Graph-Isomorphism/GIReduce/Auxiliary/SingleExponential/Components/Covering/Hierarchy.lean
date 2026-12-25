module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Make
public import GITheory.Auxiliary.SingleExponential.Components.Aggregate.Width

@[expose] public section

/-!
# Selecting the cover from two lists on the original letters

The stabilizer lists are given in the common ambient permutation
group. Restriction to the parent leaves the order of all labels
unchanged. Crossing and singleton covers use the same representation.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

open GI.Auxiliary.SingleExponential.Components

variable {G : Type} [Group G]

structure Hierarchy (G : Type) [Group G] where
  K : Subgroup G
  H : Subgroup G
  sub : K ≤ H
  k : List G
  p : List G
  l : List G
  low : listGroup k = K
  high : listGroup p = H
  top : listGroup l = ⊤

namespace Hierarchy

variable (C : Hierarchy G)

def localK : List C.H :=
  (inside C.K C.k C.low).map (Subgroup.inclusion C.sub)

theorem local_map : C.localK.map C.H.subtype = C.k := by
  rw [localK,List.map_map]
  exact inside_map C.K C.k C.low

theorem local_top : listGroup C.localK = C.K.subgroupOf C.H := by
  apply Subgroup.map_injective C.H.subtype_injective
  rw [← listGroup_map,local_map,C.low,Subgroup.map_subgroupOf_eq_of_le C.sub]

abbrev lower := inside (C.K.subgroupOf C.H) C.localK C.local_top
abbrev upper := inside C.H C.p C.high
abbrev w := C.K.relIndex C.H

variable [Finite G] {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (hi : Function.Injective π)
    (r a : ℕ)

def crossing (h : Aggregate.width s C.w r a ≤ C.w) :=
  make π hi C.K C.H C.lower (inside_top _ _ _) C.upper (inside_top _ _ _) C.l C.top
    (Aggregate.width_pos _ _ _ _) h

def single := individual C.K C.k C.low C.l C.top

def select :=
  if h : Aggregate.width s C.w r a ≤ C.w then C.crossing π hi r a h else C.single

theorem parent : (C.select π hi r a).J ≤ C.H := by
  rw [select]
  split
  · exact inside_parent _ _ _ _ _ _ _ _ _ _ _ _
  · exact C.sub

theorem narrow (h : r < a) : C.K.relIndex (C.select π hi r a).J * r < a := by
  rw [select]
  split
  · rename_i e
    apply Aggregate.small (s := s) (w := C.w) (u := C.H.index)
      ((Nat.zero_le r).trans_lt h) Subgroup.index_pos
      (size_bounds π hi C.K C.H C.lower (inside_top _ _ _)
        C.upper (inside_top _ _ _) C.l C.top (Aggregate.width_pos _ _ _ _) e).1
    exact (size_mass π hi C.K C.H C.lower (inside_top _ _ _)
      C.upper (inside_top _ _ _) C.l C.top (Aggregate.width_pos _ _ _ _) e C.sub).trans_eq
        (congrArg (2^s * ·) (Subgroup.relIndex_mul_index C.sub).symm)
  · change C.K.relIndex C.K * r < a
    rwa [Subgroup.relIndex_self,one_mul]

theorem charge {m : ℕ} (hc : C.H.index * a ≤ m) (hp : C.K.index * r ≤ m) :
    (C.select π hi r a).size * a ≤ 2^(3*s+1) * m := by
  apply Aggregate.price (w := C.w) hc
  · rwa [w,Subgroup.relIndex_mul_index C.sub]
  rw [select]
  split
  · exact (size_bounds _ _ _ _ _ _ _ _ _ _ _ _).2
  · rename_i e
    rw [single,individual_size,← Subgroup.relIndex_mul_index C.sub]
    exact Nat.mul_le_mul_right _ ((Nat.le_of_not_ge e).trans
      (Nat.le_mul_of_pos_left _ (le_max_left 1 _)))

end Hierarchy

end GI.Auxiliary.SingleExponential.Components.Covering
