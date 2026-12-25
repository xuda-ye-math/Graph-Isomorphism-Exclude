module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Derived
public import GITheory.Group.Height.Outer.Opposite.Permutation

@[expose] public section

/-!
# A height bound for the large Ree root parameters

The pair stabilizer permutes the root groups. Its kernel has derived
length at most three, so the cost of every subgroup of the outer
image is bounded by three plus the permutation cost.
-/

namespace GI.Wilson.RootData

open GI.Simple GI.Geck.Bruhat GI.Height GI.Height.OuterBudget GI.Height.OuterBudget.Opposite

variable {G : Type} {I F : Type*} [Group G] [Finite G] [Field F] [CharP F 2] [Finite F]
    [Finite I] {H U V : Subgroup G} {X : I → Subgroup G} {τ : F ≃+* F}
    {A : Subgroup (MulAut G)} (w : RootData H X τ)

include w in
theorem fits_of_permutation (p : PermutesRoots A X)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H)
    (gen : (⨆ i, X i) = ⊤) (q : A →* Outer G) (hq : Function.Surjective q) :
    Fits G (3 + 256 * multiplier * Nat.card (Set.range X)) :=
  fits_of_permutation_surjective A q hq p.permutation (w.kernel_three p ht gen)

include w in
theorem low_of_permutation (p : PermutesRoots A X)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H)
    (gen : (⨆ i, X i) = ⊤) (q : A →* Outer G) (hq : Function.Surjective q)
    (hc : Nat.card I ≤ 240) : Low G := by
  have hr := (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := X))).trans hc
  have hm : 3 + 256 * multiplier * Nat.card (Set.range X) ≤ 2^36 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _).trans (by decide)
  exact ⟨_,(Nat.pow_le_pow_left hm 2).trans ((show (2^36)^2 ≤ 256 * 2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _))),w.fits_of_permutation p ht gen q hq⟩

variable [LinearOrder I] (P : I → Prop) (cu : w.Side P U) (cv : w.Side (fun i => ¬ P i) V)
    (gen : (⨆ i, X i) = ⊤)

include cu cv gen

theorem low_of_sides (hu : ∀ a : A, U.map a.val.toMonoidHom = U)
    (hv : ∀ a : A, V.map a.val.toMonoidHom = V) (ht : ∀ a : A, H.map a.val.toMonoidHom = H)
    (q : A →* Outer G) (hq : Function.Surjective q) (hc : Nat.card I ≤ 240) : Low G :=
  w.low_of_permutation (w.permutes_of_sides P cu cv hu hv ht) ht gen q hq hc

theorem low_pair (hv : ∀ a : pair U H, V.map a.val.toMonoidHom = V)
    (hq : Function.Surjective (project U H)) (hc : Nat.card I ≤ 240) : Low G :=
  w.low_of_sides P cu cv gen (fun a => ((mem_pair U H _).mp a.property).1) hv
    (fun a => ((mem_pair U H _).mp a.property).2) (project U H) hq hc

theorem low_opposites (ht : ∀ a : pair U V, H.map a.val.toMonoidHom = H)
    (hq : Function.Surjective (project U V)) (hc : Nat.card I ≤ 240) : Low G :=
  w.low_of_sides P cu cv gen (fun a => ((mem_pair U V _).mp a.property).1)
    (fun a => ((mem_pair U V _).mp a.property).2) ht (project U V) hq hc

end GI.Wilson.RootData
