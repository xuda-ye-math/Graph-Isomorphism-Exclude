module

public import GIReduce.LogSquared.Tables.RouteRate
public import GITheory.Group.Blocks.Kernel
public import GITheory.Table.Fixed.OrbitLayer

@[expose] public section

/-!
# Numbering the orbits of a moving family of subgroups

Keys move under the ambient group. A row is identified only with
other rows carrying the same key. The kernel of the presentation
may act trivially throughout, so faithfulness is not required.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

structure Bundle (ρ : RightAction G (Fin n)) (X : Type) where
  action : RightAction G X
  keys : List X
  all : ∀ i, i ∈ keys
  part : X → Subgroup G
  gens : X → List G
  generated : ∀ i, listGroup (gens i) = part i
  conjugate : ∀ i g h, h ∈ part i → g⁻¹ * h * g ∈ part (action.act i g)

namespace Bundle

variable (P : Bundle ρ X)

def rel : Setoid (X × Fin n) where
  r x y := x.1 = y.1 ∧ ρ.orbitPartition (P.part x.1) x.2 y.2
  iseqv := {
    refl := fun x => ⟨rfl,(ρ.orbitPartition (P.part x.1)).refl _⟩
    symm := by
      rintro ⟨i,x⟩ ⟨j,y⟩ ⟨e,h⟩
      change i = j at e
      subst j
      exact ⟨rfl,(ρ.orbitPartition (P.part i)).symm h⟩
    trans := by
      rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨e,h⟩ ⟨e',h'⟩
      change i = j at e
      subst j
      exact ⟨e',(ρ.orbitPartition (P.part i)).trans h h'⟩ }

theorem invariant : (P.action.prod ρ).Invariant P.rel := by
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨e,h⟩ g
  change i = j at e
  subst j
  change ∃ u ∈ P.part i, ρ.act x u = y at h
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨rfl,g⁻¹ * u * g,P.conjugate i g u hu,?_⟩
  change ρ.act (ρ.act x g) (g⁻¹ * u * g) = ρ.act (ρ.act x u) g
  rw [ρ.act_mul,ρ.act_mul,ρ.act_inv]

variable [DecidableEq X]

instance : DecidableRel P.rel.r := fun x y =>
  let _ := OrbitLayer.test ρ (P.gens x.1) (P.generated x.1)
  inferInstanceAs (Decidable (x.1 = y.1 ∧ (ρ.orbitPartition (P.part x.1)).r x.2 y.2))

def codes := ((P.keys ×ˢ (List.finRange n)).map (Quotient.mk P.rel)).dedup

theorem covers (x : Quotient P.rel) : x ∈ P.codes := by
  induction x using Quotient.inductionOn with
  | _ x => exact List.mem_dedup.mpr (List.mem_map_of_mem
      (List.mem_product.mpr ⟨P.all x.1,List.mem_finRange x.2⟩))

def number : Quotient P.rel ≃ Fin P.codes.length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (P.covers x)⟩
  invFun := P.codes.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (List.nodup_dedup _) i)

abbrev Index := Fin P.codes.length

def cell (i : X) (x : Fin n) : P.Index := P.number (Quotient.mk P.rel (i,x))

theorem cell_eq (i j : X) (x y : Fin n) :
    P.cell i x = P.cell j y ↔ i = j ∧ ∃ u ∈ P.part i, ρ.act x u = y :=
  P.number.injective.eq_iff.trans ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s := P.rel) h⟩

theorem represent (a : P.Index) : ∃ i x, P.cell i x = a := by
  obtain ⟨z,rfl⟩ := P.number.surjective a
  obtain ⟨⟨i,x⟩,rfl⟩ := Quotient.mk_surjective z
  exact ⟨i,x,rfl⟩

theorem count : P.codes.length ≤ P.keys.length * n := by
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_map,List.length_product,List.length_finRange]

end Bundle
end GI.LogSquared.Star
