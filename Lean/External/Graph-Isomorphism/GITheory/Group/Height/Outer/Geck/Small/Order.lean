module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Order bounds from the Bruhat decomposition

The representative group acts on the roots with kernel the torus.
Counting the image by all functions on the root set and using the
surjection from the three factors of the Bruhat decomposition gives
an order estimate without exact root counts or an exact order formula.
-/

namespace GI.Geck.Bruhat.Datum

variable {G I : Type*} [Group G] [Finite G] [Finite I] (D : Datum G I)

theorem representative_order (hk : ∀ n : D.N, D.σ n = 1 → n.val ∈ D.H) :
    Nat.card D.N ≤ Nat.card D.H * Nat.card I ^ Nat.card I := by
  have hker : Nat.card D.σ.ker ≤ Nat.card D.H := by
    let f : D.σ.ker → D.H := fun n => ⟨n.val.val,hk n.val n.property⟩
    exact Nat.card_le_card_of_injective f (fun _ _ he =>
      Subtype.ext (Subtype.ext (congrArg (fun h : D.H => h.val) he)))
  have him : Nat.card D.σ.range ≤ Nat.card I ^ Nat.card I := by
    rw [← Nat.card_fun]
    exact Nat.card_le_card_of_injective (fun n : D.σ.range => n.val.toFun)
      (fun _ _ he => Subtype.ext (Equiv.ext (congrFun he)))
  rw [← D.σ.ker.card_mul_index,Subgroup.index_ker]
  exact Nat.mul_le_mul hker him

theorem cell_order (hc : D.Cells) (hk : ∀ n : D.N, D.σ n = 1 → n.val ∈ D.H) :
    Nat.card G ≤ Nat.card D.U * (Nat.card D.H * Nat.card I ^ Nat.card I) * Nat.card D.U := by
  let f : (D.U × D.N) × D.U → G := fun t => t.1.1.val * t.1.2.val * t.2.val
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨u,hu,n,hn,v,hv,he⟩ := hc g
    exact ⟨((⟨u,hu⟩,⟨n,hn⟩),⟨v,hv⟩),he.symm⟩
  have h := Nat.card_le_card_of_surjective _ hf
  rw [Nat.card_prod,Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (D.representative_order hk)))

theorem small_order {q k n : ℕ} (hc : D.Cells)
    (hk : ∀ r : D.N, D.σ r = 1 → r.val ∈ D.H)
    (hu : Nat.card D.U ≤ q^n) (ht : Nat.card D.H ≤ q^n)
    (hi : Nat.card I ≤ n) (hn : n ≤ 256) (hq : q ≤ 2^k) :
    Nat.card G ≤ 2 ^ (n * (3*k+8)) := by
  have hf : Nat.card I ^ Nat.card I ≤ (2^8)^n :=
    (Nat.pow_le_pow_left (hi.trans hn) _).trans (Nat.pow_le_pow_right (by decide) hi)
  have hq' := Nat.pow_le_pow_left hq n
  refine (D.cell_order hc hk).trans ((Nat.mul_le_mul
    (Nat.mul_le_mul (hu.trans hq') (Nat.mul_le_mul (ht.trans hq') hf)) (hu.trans hq')).trans ?_)
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact le_of_eq (congrArg (fun m : ℕ => 2^m) (by ring))

end GI.Geck.Bruhat.Datum
