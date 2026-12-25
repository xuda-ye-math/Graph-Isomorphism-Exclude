module

public import GITheory.Group.Height.Outer.Geck.Small.Image
public import GITheory.Group.Height.Outer.Geck.Bruhat.RestrictLaws

@[expose] public section

/-!
# Small-field bounds in an ambient representation

Root relations and the order bounds on the positive subgroup and
torus can be proved in the ambient representation. The group they
generate has the required Bruhat decomposition. Every finite image
inherits the outer height bound.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup GI.Height.OuterBudget

section Images

variable {G I : Type*} [Group G] [Finite I] (D : Datum G I) (h : D.Laws)
    (K : Subgroup G) [Finite K] (hN : D.N ≤ K) (hx : ∀ i, D.X i ≤ K)
    {F : I → Type*} [∀ i, Field (F i)] (w : RootWeights D.H D.X F)
    {q : ℕ} (hf : ∀ i, Nat.card (F i) ≤ q)

include h hN hx w hf

theorem low_small_ambient {T : Type} [Group T] [Finite T] {n k r : ℕ}
    (hu : Nat.card D.U ≤ q^n) (ht : Nat.card D.H ≤ q^n)
    (hi : Nat.card I ≤ n) (hr : Nat.card D.simple ≤ r)
    (hn : n ≤ 256) (hq : q ≤ 2^k)
    (budget : n * (3*k+8) * (r*(2*k)) ≤ 2^20)
    (gen : closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K)
    (f : K →* T) (onto : Function.Surjective f) : Low T := by
  have laws := D.restrict_laws h K hN hx
  have generated := D.restrict_generated K hN hx gen
  refine (D.restrict K hN).low_small_image ((D.restrict K hN).cells laws generated)
    (fun t => (laws.kernel t).mp) generated ?_ ?_ ?_ hi hr hn hq budget f onto
  · intro i
    rw [D.restrict_X,Nat.card_congr (subgroupOfEquivOfLe (hx i)).toEquiv,w.card_root]
    exact hf i
  · rw [D.restrict_U K hN hx,Nat.card_congr (subgroupOfEquivOfLe (D.U_le K hx)).toEquiv]
    exact hu
  rw [D.restrict_H,Nat.card_congr (subgroupOfEquivOfLe (h.H_le.trans hN)).toEquiv]
  exact ht

theorem low_small_quotient {T : Type} [Group T] [Finite T]
    (hu : Nat.card D.U ≤ q^240) (ht : Nat.card D.H ≤ q^240)
    (hi : Nat.card I ≤ 240) (hr : Nat.card D.simple ≤ 8) (hq : q ≤ 256)
    (gen : closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K)
    (f : K →* T) (onto : Function.Surjective f) : Low T :=
  D.low_small_ambient (k := 8) h K hN hx w hf hu ht hi hr (by decide) hq (by decide) gen f onto

theorem low_small_diagram_quotient {T : Type} [Group T] [Finite T]
    (hu : Nat.card D.U ≤ q^72) (ht : Nat.card D.H ≤ q^72)
    (hi : Nat.card I ≤ 72) (hr : Nat.card D.simple ≤ 6) (hq : q ≤ 2^15)
    (gen : closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K)
    (f : K →* T) (onto : Function.Surjective f) : Low T :=
  D.low_small_ambient h K hN hx w hf hu ht hi hr (by decide) hq (by decide) gen f onto

end Images

theorem low_small_subgroup {G : Type} {I : Type*} [Group G] [Finite I]
    (D : Datum G I) (h : D.Laws) (K : Subgroup G) [Finite K]
    (hN : D.N ≤ K) (hx : ∀ i, D.X i ≤ K)
    {F : I → Type*} [∀ i, Field (F i)] (w : RootWeights D.H D.X F)
    {q : ℕ} (hf : ∀ i, Nat.card (F i) ≤ q)
    (hu : Nat.card D.U ≤ q^240) (ht : Nat.card D.H ≤ q^240)
    (hi : Nat.card I ≤ 240) (hr : Nat.card D.simple ≤ 8) (hq : q ≤ 256)
    (gen : closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K) :
    Low K :=
  D.low_small_quotient h K hN hx w hf hu ht hi hr hq gen (MonoidHom.id K) Function.surjective_id

end GI.Geck.Bruhat.Datum
