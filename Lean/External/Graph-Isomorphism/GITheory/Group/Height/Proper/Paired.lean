module

public import GITheory.Group.Height.Proper.RootBound
public import GITheory.Group.Classical.Models

@[expose] public section

/-!
# Automorphisms of central quotients with paired linear blocks

The class estimate of a rank-two element directly gives a power of
the group order. No permutation representation of the simple target is
required. The very small cases are kept as an absolute order bound.
-/

namespace GI

universe u v

namespace ClassicalGroup

open Matrix
variable {T : Type u} [Group T] {F Z : Type v} [Field F] [Finite F]
    [AddCommGroup Z] [Module F Z] [Finite Z] {k : ℕ} [NeZero k]
    {σ : F ≃+* F} {K G : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}

theorem Contains.aut_power [Finite T] [IsSimpleGroup T] (h : Contains σ G)
    (q : G →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center G)
    (hz : Nat.card Z ≤ (Nat.card F ^ k) ^ 4) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 68 := by
  let f := (block (ι := Pair k) σ Z).codRestrict G h
  have hf : Function.Injective f :=
    fun _ _ he => block_injective σ (congrArg Subtype.val he)
  obtain ⟨E,_,_,p,hp,he⟩ := extension F k
  let a := q.comp (f.comp p)
  have ha : a ≠ 1 := by
    intro hh
    exact root_ne (f.comp p) (hf.comp hp) q hk (show (0 : Fin 2) ≠ 1 by decide)
      (show a _ = 1 from DFunLike.congr_fun hh _)
  have hv : Nat.card (Space (Pair k) F Z) ≤ Nat.card E ^ 8 := by
    rw [he]
    exact space_bound hz
  have hij : (Sum.inl 0 : Pair k) ≠ Sum.inr 0 := by simp
  obtain ⟨v,ℓ,hr⟩ := block_rank (Z := Z) σ hij
  have hx := root_ne f hf q hk hij
  have hh := Simple.LowRank.order_class G.subtype Subtype.val_injective q hq a ha hv
    _ hx le_rfl (show Simple.LowRank G.subtype _ 2 from ⟨v,ℓ,hr⟩)
  exact Simple.aut_of_class a ha hx hh.1

theorem Contains.derived_bound (hg : Contains σ G)
    (hd : ⁅G,G⁆ ≤ K) (q : K →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center K) (hz : Nat.card Z ≤ (Nat.card F ^ k) ^ 4) :
    Simple.BoundedRoot.{u,v} T 128 ∨ Simple.PairedLinear.{u,v} T 4 := by
  by_cases hc : 2 ≤ k ∨ 4 ≤ Nat.card F
  · exact Or.inr ⟨k,inferInstance,F,Z,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,σ,K,q,fun g => hd (hg.derived hc g),hq,hk,hz⟩
  left
  apply Simple.BoundedRoot.of_small
  let V := Space (Pair k) F Z
  let _ : Finite K := Finite.of_injective (fun g : K => g.val.toFun)
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have hv : Nat.card V ≤ Nat.card F ^ 8 := by
    have ht : k = 1 := le_antisymm (by omega) (Nat.pos_of_ne_zero (NeZero.ne k))
    have hs := space_bound hz
    rwa [show (Nat.card F ^ k) ^ (4+4) = Nat.card F ^ 8 by rw [ht,pow_one]] at hs
  have hl : Module.finrank F V ≤ 8 := by
    apply (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := F))).mp
    rwa [← Module.natCard_eq_pow_finrank]
  have ho := Simple.linear_order (fun g : K => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) q hq
  exact ho.trans ((Nat.pow_le_pow_right (Nat.card_pos (α := V)) hl).trans
    ((Nat.pow_le_pow_left (hv.trans (Nat.pow_le_pow_left
      (show Nat.card F ≤ 3 by omega) _)) 8).trans (by decide)))

end ClassicalGroup

namespace Simple

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem PairedLinear.aut_power (h : PairedLinear.{u,v} T 4) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 68 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q,hg,hq,hk,hz⟩ := h
  exact hg.aut_power q hq hk hz

theorem ProjectiveSymplectic.aut_power (h : ProjectiveSymplectic.{u,v} T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 4 := by
  obtain ⟨s,hs,hl⟩ := h.four
  exact aut_generators s hs hl.le

end Simple
end GI
