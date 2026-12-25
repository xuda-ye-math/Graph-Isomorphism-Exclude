module

public import GITheory.Auxiliary.SingleExponential.Coloring.Primitive
public import GITheory.Position.Batches.Mixed.Restriction

@[expose] public section

/-!
# The oriented stabilizer

Require even permutations on each nonempty color class, indexed by one
of its letters. Repeated indices in the tuple of signs are harmless.
Two independent index bounds count the ordinary assignments and the signs.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} [Fintype X] [DecidableEq X] {c d : Paint X} {g : Perm X}

def ordinary (c : Paint X) : Subgroup (Perm X) where
  carrier := {g | Preserves c g}
  one_mem' _ := rfl
  mul_mem' {_ _} hm hn x := (hm _).trans (hn x)
  inv_mem' {g} hm x := by simpa using (hm (g⁻¹ x)).symm

def part (c : Paint X) (x : X) := Finset.univ.filter fun y => c y = c x

omit [DecidableEq X] in
@[simp] theorem mem_part (x y : X) : y ∈ part c x ↔ c y = c x := by
  simp [part]

omit [DecidableEq X] in
theorem Preserves.stable (h : Preserves c g) (x : X) : Stable g (part c x) := by
  intro y
  rw [mem_part,mem_part,h y]

def signs (c : Paint X) : ordinary c →* (X → ℤˣ) := MonoidHom.pi fun x =>
  Perm.sign.comp (maskHom (ordinary c).subtype (part c x)
    (fun g => Preserves.stable g.property x))

def oriented (c : Paint X) := (signs c).ker.map (ordinary c).subtype

theorem mem_oriented : g ∈ oriented c ↔
    ∃ h : Preserves c g, ∀ x, Perm.sign (mask g (part c x) (h.stable x)) = 1 := by
  constructor
  · rintro ⟨⟨_,he⟩,hk,rfl⟩
    exact ⟨he,fun x => congrFun (MonoidHom.mem_ker.mp hk) x⟩
  · rintro ⟨he,hk⟩
    exact ⟨⟨g,he⟩,MonoidHom.mem_ker.mpr (funext hk),rfl⟩

theorem preserves (h : g ∈ oriented c) : Preserves c g := (mem_oriented.mp h).choose

omit [DecidableEq X] in
theorem ordinary_index (hc : cost c ≤ k) : (ordinary c).index ≤ 2^(2*k+Fintype.card X) := by
  rw [Subgroup.index_eq_card]
  let f (q : Perm X ⧸ ordinary c) : Cheap X k :=
    ⟨c ∘ (q.out⁻¹ : Perm X), (cost_comp c q.out⁻¹).trans_le hc⟩
  refine le_trans (Nat.card_le_card_of_injective f ?_) (cheap_card k)
  intro p q he
  have h : p.out⁻¹ * q.out ∈ ordinary c := by
    intro x
    have hy := congrFun (congrArg Subtype.val he) (q.out x)
    simpa [f] using hy
  exact (Quotient.out_eq p).symm.trans ((QuotientGroup.eq.mpr h).trans (Quotient.out_eq q))

theorem oriented_index (hc : cost c ≤ k) : (oriented c).index ≤ 2^(2*k+2*Fintype.card X) := by
  have hb : Nat.card (signs c).range ≤ 2^Fintype.card X := by
    refine (Nat.card_le_card_of_injective _ (signs c).range.subtype_injective).trans ?_
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,
      Nat.card_eq_fintype_card]
  rw [oriented,Subgroup.index_map_subtype,Subgroup.index_ker,
    show 2*k+2*Fintype.card X = Fintype.card X+(2*k+Fintype.card X) by omega,pow_add]
  exact Nat.mul_le_mul hb (ordinary_index hc)

end GI.Auxiliary.SingleExponential.Coloring
