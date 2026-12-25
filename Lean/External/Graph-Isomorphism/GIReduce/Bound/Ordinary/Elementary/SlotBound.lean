module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Outer
public import GIReduce.Bound.Ordinary.Elementary.SlotSource
public import GIReduce.Bound.Ordinary.Elementary.OrbitPair
public import GITheory.Vector.Source.Transitive.Classified

@[expose] public section

/-!
# Minimum indices charged to the permutation degree

Independent slot algebras require just one transitive domain. A
general simple constituent of the adjoint action can instead use
the two-domain argument. The exponent is explicit in both cases.
-/

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra GI.Abelian.Types GI.Simple

variable {p : ℕ} [Fact p.Prime] {H G V X I : Type} [Group H] [Group G]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : LinearRight (ZMod p) G V}
    (S : Origin H ρ) (π : H →* Equiv.Perm X) [Finite X] (hπ : Function.Injective π)
    [Fintype I] {T : I → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)] {c : ℕ}

theorem orbit_size (x : X) : Nat.card ↥(S.orbit π x) ≤ Nat.card X :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

include S hπ

theorem slot_bound [Nontrivial V] (B : Independent ρ T)
    (hc : 1 ≤ c) (ho : OuterSections c) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*c) := by
  obtain ⟨x,hx⟩ := S.slots π B hπ
  let R := S.subgroup B.D
  exact (transitive_image hc ho (R.atPoint π x) (R.transitive π x)
    (B.f.comp R.target) (B.onto.comp R.surjective) hx).trans
      (Nat.pow_le_pow_left (R.orbit_size π x) _)

theorem slot_bound_classified [Nontrivial V] (B : Independent ρ T)
    (main : GI.CFSG.Factors) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*GI.CFSG.Scale.outerPower) :=
  S.slot_bound π hπ B GI.CFSG.Scale.outerPower_pos (.of_order main.outer_order)

theorem slot_bound_solvable [Nontrivial V] (B : Independent ρ T)
    (outer : OuterSolvable.{0}) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ 2 :=
  S.slot_bound π hπ B (le_refl 1) (.of_solvable outer)

variable {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Nontrivial W]
    {σ : LinearRight (ZMod p) G W}

theorem adjoint_bound (hs : σ.Simple) (ht : Section ρ.onEnd ⊤ σ ⊤)
    (f : G →* ∀ i, T i) (hf : Function.Surjective f) (hk : σ.left.ker ≤ f.ker)
    (hc : 1 ≤ c) (ho : OuterSections c) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (4*c) := by
  obtain ⟨x,y,h⟩ := S.two_orbits π hπ hs ht
  have hk' : (S.atPoint π x).ker ⊓ (S.atPoint π y).ker ≤ (f.comp S.target).ker :=
    fun g hg => hk (show S.target g ∈ σ.left.ker from h hg)
  rw [show 4*c = 2*c + 2*c by omega,Nat.pow_add]
  exact (two_images hc ho (S.atPoint π x) (S.atPoint π y) (S.transitive π x)
    (S.transitive π y) _ (hf.comp S.surjective) hk').trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left (S.orbit_size π x) _)
        (Nat.pow_le_pow_left (S.orbit_size π y) _))

end GI.Vector.Source.Origin
