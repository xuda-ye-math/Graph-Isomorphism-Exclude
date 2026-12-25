module

public import GITheory.Auxiliary.SingleExponential.Components.Covering.Crossing
public import GIReduce.Position.Batches.SubgroupScan

@[expose] public section

/-!
# Restricting a permutation to a stable prefix

Fill the other positions by the identity to keep the original letter
domain. On a setwise stabilizer this is a homomorphism. Extend it to
a total operation by returning the identity for a failed mask test.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

open GI.Position.Batches

section

variable {G : Type*} [Group G] (K : Subgroup G) (l : List G) (h : listGroup l = K)

def inside : List K :=
  l.attachWith (· ∈ K) (by
    intro g hg
    rw [← h]
    exact Subgroup.subset_closure hg)

theorem inside_map : (inside K l h).map K.subtype = l :=
  List.attachWith_map_subtype_val _

theorem inside_top : listGroup (inside K l h) = ⊤ := by
  apply Subgroup.map_injective K.subtype_injective
  rw [← listGroup_map,inside_map,h,← MonoidHom.range_eq_map,Subgroup.range_subtype]

end

variable {G : Type*} [Group G] {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (t : ℕ)

abbrev stable := mask π (initial s t)

def truncate (g : G) (x : Fin s) := if x.val < t then π g x else x

theorem truncate_mul {g h : G} (hh : h ∈ stable π t) (x : Fin s) :
    truncate π t (g*h) x = truncate π t g (truncate π t h x) := by
  unfold truncate
  by_cases e : x.val < t
  · have f : (π h x).val < t := (hh x).mpr e
    rw [ite_eq_left e,ite_eq_left e,ite_eq_left f,map_mul,Equiv.Perm.mul_apply]
  · rw [ite_eq_right e,ite_eq_right e,ite_eq_right e]

theorem truncate_one (x : Fin s) : truncate π t 1 x = x := by simp [truncate]

def block : stable π t →* Equiv.Perm (Fin s) where
  toFun g :=
    { toFun := truncate π t g.val
      invFun := truncate π t g.val⁻¹
      left_inv x := by rw [← truncate_mul π t g.property,inv_mul_cancel,truncate_one]
      right_inv x := by rw [← truncate_mul π t ((stable π t).inv_mem g.property),
        mul_inv_cancel,truncate_one] }
  map_one' := Equiv.ext (truncate_one π t)
  map_mul' g h := Equiv.ext (truncate_mul π t h.property)

open scoped Classical

def restricted (g : G) :=
  if h : g ∈ stable π t then block π t ⟨g,h⟩ else 1

theorem restricted_apply (g : G) (x : Fin s) :
    restricted π t g x = if g ∈ stable π t then truncate π t g x else x := by
  rw [restricted]
  split <;> rfl

theorem restricted_eq {g h : G} (hg : g ∈ stable π t) (hh : h ∈ stable π t) :
    restricted π t g = restricted π t h ↔ agrees π (initial s t) g h := by
  constructor
  · intro e x hx
    have a := DFunLike.congr_fun e x
    simpa only [restricted_apply,ite_eq_left hg,ite_eq_left hh,truncate,
      ite_eq_left (show x.val < t from hx)] using a
  · intro e
    apply Equiv.ext
    intro x
    rw [restricted_apply,restricted_apply,ite_eq_left hg,ite_eq_left hh,truncate,truncate]
    split
    · exact e x ‹_›
    · rfl

end GI.Auxiliary.SingleExponential.Components.Covering
