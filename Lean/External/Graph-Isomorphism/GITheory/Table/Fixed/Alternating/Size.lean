module

public import GITheory.Table.Fixed.Alternating.Partition
public import GITheory.Group.Blocks

@[expose] public section

/-!
# Size bounds for small blocks

Label each point by its ordinal within its cell. The induced permutation
of cells and the output labels at all points determine the permutation.
-/

namespace GI.Tables.Fixed.Recognition.Partition

open Equiv

variable {G X : Type} [Group G] [Fintype X] {r : Setoid X} {ρ : RightAction G X}

theorem fiber (x : X) :
    Nat.card {y // Quotient.mk r y = Quotient.mk r x} = (cell r x).card := by
  have h : {y // Quotient.mk r y = Quotient.mk r x} ≃ ↥(cell r x) :=
    Equiv.subtypeEquivRight fun y => by
      rw [Quotient.eq,mem]
      exact ⟨r.symm,r.symm⟩
  rw [Nat.card_congr h,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem half (hr : ρ.Invariant r) (ht : ρ.Transitive) (hb : r ≠ ⊥) :
    Nat.card (Quotient r) ≤ Fintype.card X / 2 := by
  classical
  let := Fintype.ofFinite (Quotient r)
  obtain ⟨x,y,hxy,hne⟩ := exists_pair r hb
  have hl : 2 ≤ (cell r x).card := Finset.one_lt_card.mpr
    ⟨x,(mem r x x).mpr (r.refl x),y,(mem r x y).mpr hxy,hne⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [← Nat.card_eq_fintype_card,← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)),
    Nat.card_sigma,Nat.card_eq_fintype_card,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun a _ => by
    rw [ht.equal_blocks hr a (Quotient.mk r x),fiber]
    exact hl

theorem encode (h : ∀ x, (cell r x).card ≤ 4) :
    ∃ e : X → Fin 4, ∀ x y, Quotient.mk r x = Quotient.mk r y → e x = e y → x = y := by
  classical
  have he (a : Quotient r) : Nonempty ({y // Quotient.mk r y = a} ↪ Fin 4) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card,Fintype.card_fin]
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    rw [fiber]
    exact h x
  let f := fun a => (he a).some
  refine ⟨fun x => f (Quotient.mk r x) ⟨x,rfl⟩,?_⟩
  intro x y hx hy
  have h' (a b : Quotient r) (e : a = b) (u : {z // Quotient.mk r z = a})
      (v : {z // Quotient.mk r z = b}) (h : f a u = f b v) : u.val = v.val := by
    subst b
    exact congrArg Subtype.val ((f a).injective h)
  exact h' _ _ hx ⟨x,rfl⟩ ⟨y,rfl⟩ hy

theorem small (hf : Function.Injective ρ.toPerm) (hr : ρ.Invariant r)
    (ht : ρ.Transitive) (hb : r ≠ ⊥) (x : X) (hx : (cell r x).card ≤ 4) :
    Nat.card G ≤ (Fintype.card X / 2).factorial * 4 ^ Fintype.card X := by
  obtain ⟨e,he⟩ := encode (r := r) fun y => by
    rw [← fiber,ht.equal_blocks hr _ (Quotient.mk r x),fiber]
    exact hx
  let w : G → Perm (Quotient r) × (X → Fin 4) :=
    fun g => ((ρ.onBlocks r hr).toPerm g,fun y => e (ρ.toPerm g y))
  have hw : Function.Injective w := by
    intro g k h
    apply hf
    ext y
    exact he _ _ (congrArg (fun v => v.1 (Quotient.mk r y)) h)
      (congrArg (fun v => v.2 y) h)
  apply (Nat.card_le_card_of_injective w hw).trans
  rw [Nat.card_prod,Nat.card_perm,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := X)]
  exact Nat.mul_le_mul_right _ (Nat.factorial_le (half hr ht hb))

theorem pointwise (hf : Function.Injective ρ.toPerm)
    (hr : ∀ (g : G) x, r (ρ.toPerm g x) x) (h : ∀ x, (cell r x).card ≤ 4) :
    Nat.card G ≤ 4 ^ Fintype.card X := by
  obtain ⟨e,he⟩ := encode h
  let w : G → X → Fin 4 := fun g x => e (ρ.toPerm g x)
  have hw : Function.Injective w := by
    intro g k h'
    apply hf
    ext y
    exact he _ _ (Quotient.sound (r.trans (hr g y) (r.symm (hr k y)))) (congrFun h' y)
  apply (Nat.card_le_card_of_injective w hw).trans
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]

end GI.Tables.Fixed.Recognition.Partition
