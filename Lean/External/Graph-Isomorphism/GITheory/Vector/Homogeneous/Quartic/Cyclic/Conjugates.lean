module

public import GITheory.Algebra.Finite.Local
public import GITheory.Group.Services.Search.Domain
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section

/-!
# Simultaneous stabilization of a list of conjugates

The action is evaluated in the denoted normal subgroup, while the actual
generating lists stay in the faithful permutation cover. Each stabilizer
calculation needs a bound for one generator orbit, irrespective of the
index of the final pointwise stabilizer.
-/

namespace GI.Quartic

open GI.FiniteAlgebra.Transport GI.Service GI.Tables Subgroup

variable {H G Y X : Type} [Group H] [Group G]

section

variable [DecidableEq H] [DecidableEq X] [Fintype X] [DecidableEq Y]
    (D : Domain H X) (ρ : RightAction H Y) (cap : ℕ)

def fixMany : List Y → List H → List H
  | [],s => s
  | x::xs,s => fixMany xs (D.reduce ((Bounded.stabilize ρ x s cap).getD []))

theorem fixMany_correct (xs : List Y) (s : List H)
    (hb : ∀ x ∈ xs, Small ρ cap (listGroup s) x) (g : H) :
    g ∈ listGroup (fixMany D ρ cap xs s) ↔ g ∈ listGroup s ∧ ∀ x ∈ xs, ρ.act x g = x := by
  induction xs generalizing s with
  | nil => simp [fixMany]
  | cons x xs ih =>
    obtain ⟨R,hR⟩ := (hb x List.mem_cons_self).representatives
    have he : Bounded.stabilize ρ x s cap = some (Sift.schreierList ρ x s R) := by
      rw [Bounded.stabilize,hR]; rfl
    have hl := (D.reduce_eq _).trans (Bounded.stabilize_correct he).1
    rw [fixMany,he,Option.getD_some,ih _ ?_,hl,mem_inf,RightAction.mem_stabilizer,
      List.forall_mem_cons,and_assoc]
    intro y hy T ht
    apply hb y (List.mem_cons_of_mem _ hy)
    intro z hz
    obtain ⟨w,hw,rfl⟩ := ht z hz
    exact ⟨w,(hl.le hw).1,rfl⟩

theorem fixMany_short (xs : List Y) (s : List H) (hs : s.length ≤ Fintype.card X ^ 2) :
    (fixMany D ρ cap xs s).length ≤ Fintype.card X ^ 2 := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih => exact ih _ (D.reduce_bound _)

end

variable (π : H →* G) (K : Subgroup G) [K.Normal]

def byConjugation : RightAction H K where
  act x g := MulAut.conjNormal (π g)⁻¹ x
  act_one x := by rw [map_one,inv_one,map_one]; rfl
  act_mul g h x := by rw [map_mul,mul_inv_rev,map_mul]; rfl

theorem conjugate_eq (y x : K) (g : H) (hg : π g = y.val) :
    (byConjugation π K).act x g = y⁻¹*x*y := by
  apply Subtype.ext
  change (MulAut.conjNormal (π g)⁻¹ x).val = _
  rw [MulAut.conjNormal_apply,inv_inv,hg]
  rfl

theorem fixes_iff (y x : K) (g : H) (hg : π g = y.val) :
    (byConjugation π K).act x g = x ↔ x*y = y*x := by
  rw [conjugate_eq π K y x g hg,mul_assoc,inv_mul_eq_iff_eq_mul]

theorem small_conjugates [Finite G] (L : Subgroup K) (x : K) {cap : ℕ}
    (h : Nat.card (Set.range fun y : L => y.val⁻¹*x*y.val) ≤ cap) :
    Small (byConjugation π K) cap ((L.map K.subtype).comap π) x := by
  intro T ht
  let Y := Set.range fun y : L => y.val⁻¹*x*y.val
  have hm (z : T) : z.val ∈ Y := by
    obtain ⟨g,⟨y,hy,hg⟩,hg'⟩ := ht _ z.property
    exact ⟨⟨y,hy⟩,(conjugate_eq π K y x g hg.symm).symm.trans hg'⟩
  let e : T → Y := fun z => ⟨z.val,hm z⟩
  have he := Nat.card_le_card_of_injective e
    (fun _ _ he => Subtype.ext (congrArg (fun z : Y => z.val) he))
  rw [Nat.card_eq_fintype_card (α := T),Fintype.card_coe] at he
  exact he.trans h

variable [DecidableEq H] [DecidableEq X] [Fintype X] [DecidableEq K]
    (D : Domain H X) (s : List H) (t : List K) (L E : Subgroup K) (cap : ℕ)

theorem centralizer_list [Finite G]
    (hs : listGroup s = (L.map K.subtype).comap π)
    (ht : listGroup t = E)
    (hb : ∀ x ∈ E, Nat.card (Set.range fun y : L => y.val⁻¹*x*y.val) ≤ cap) :
    listGroup (fixMany D (byConjugation π K) cap t s) =
      ((L ⊓ centralizer (E : Set K)).map K.subtype).comap π := by
  have hsmall (x : K) (hx : x ∈ t) : Small (byConjugation π K) cap (listGroup s) x := by
    rw [hs]
    exact small_conjugates π K L x (hb x (ht.le (subset_closure hx)))
  ext g
  rw [fixMany_correct _ _ _ _ _ hsmall,hs]
  have hc (y : K) (hy : π g = y.val) :
      (∀ x ∈ t, (byConjugation π K).act x g = x) ↔ y ∈ centralizer (E : Set K) := by
    rw [← ht,listGroup,centralizer_closure,mem_centralizer_iff]
    exact forall_congr' fun x => forall_congr' fun _ => fixes_iff π K y x g hy
  constructor
  · rintro ⟨⟨y,hy,he⟩,hm⟩
    exact ⟨y,⟨hy,(hc y he.symm).mp hm⟩,he⟩
  rintro ⟨y,⟨hy,hz⟩,he⟩
  exact ⟨⟨y,hy,he⟩,(hc y he.symm).mpr hz⟩

end GI.Quartic
