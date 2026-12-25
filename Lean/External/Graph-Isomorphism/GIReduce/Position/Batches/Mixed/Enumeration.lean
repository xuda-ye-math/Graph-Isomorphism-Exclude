module

public import GIReduce.Position.Batches.Mixed.Support

@[expose] public section

/-!
# Enumerating a batch from generators

The coordinates of a supported element on a batch of size b give an
injection into b independent local groups and a permutation of b points.
Use the resulting upper bound to stop a regular-action orbit search.
-/

namespace GI.Position.Batches.Mixed

open Equiv

variable {S : Type*} [Group S] [DecidableEq S] (us : List S) (k : ℕ)

def enumerate : List S := Sift.stages (regular S) 1 us k

theorem enumerate_length [Finite S] : (enumerate us k).length ≤ Nat.card S := by
  let := Fintype.ofFinite S
  rw [enumerate,← Sift.reached_card,Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

theorem enumerate_complete [Finite S] (hk : Nat.card S ≤ k) (hu : listGroup us = ⊤)
    (g : S) : g ∈ enumerate us k := by
  let := Fintype.ofFinite S
  have hg : g ∈ listGroup us := by rw [hu]; trivial
  have h : (regular S).act 1 g ∈ Sift.reached (regular S) 1 us k := by
    by_contra hm
    rw [Nat.card_eq_fintype_card] at hk
    exact ((Finset.card_le_univ _).trans hk).not_gt (Sift.strict_growth _ _ _ hg _ hm)
  obtain ⟨u,ha,he⟩ := (Sift.mem_reached _ _ _).mp h
  exact (mul_left_cancel (show 1*u = 1*g from he)) ▸ ha

namespace Layout

universe v
variable {G X : Type v} {ι P : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
  (A : Layout G X ι) (B : Finset X)

def coordinates (m : A.batch B) :
    (∀ i : B, A.locals (A.color i.val)) × Perm B :=
  ⟨fun i => ⟨m.val.val.base i.val,A.local_mem m.val i.val⟩,(trim A.action B m).outer⟩

theorem coordinates_injective : Function.Injective (A.coordinates B) := by
  intro u v h
  apply trim_injective A.action B A.ambient.subtype_injective
  exact Wreath.ext (funext fun i => congrArg (fun p => (p.1 i).val) h)
    (congrArg Prod.snd h)

def cap (b t : ℕ) := (2^t)^b * b.factorial

theorem batch_size [Finite G] (t : ℕ) (hl : ∀ i, Nat.card (A.locals (A.color i)) ≤ 2^t) :
    Nat.card (A.batch B) ≤ cap B.card t := by
  refine (Nat.card_le_card_of_injective _ (A.coordinates_injective B)).trans ?_
  rw [Nat.card_prod,Nat.card_pi,Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_coe]
  refine Nat.mul_le_mul_right _ ?_
  exact (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hl (i : B).val)).trans (by simp)

variable [DecidableEq G]

def ambientEq : DecidableEq A.ambient :=
  fun g h => decidable_of_iff ((Wreath.asPair G X) g.val = (Wreath.asPair G X) h.val)
    (((Wreath.asPair G X).injective.eq_iff).trans Subtype.val_injective.eq_iff)

variable [Fintype P] [DecidableEq P]
  (R : Domain A.action P) (xs : List X) (s : List A.ambient)
  (hx : ∀ i, i ∈ xs) (hs : listGroup s = ⊤) (t : ℕ)

def elements : List (A.batch B) :=
  let := A.ambientEq
  enumerate (A.batchGenerators R xs s hx hs B) (cap B.card t)

variable [Finite G] (hl : ∀ i, Nat.card (A.locals (A.color i)) ≤ 2^t)

include hl in
theorem elements_complete (g : A.batch B) : g ∈ A.elements B R xs s hx hs t := by
  let := A.ambientEq
  exact enumerate_complete _ _ (A.batch_size B t hl) (A.batchGenerators_top R xs s hx hs B) g

include hl in
theorem elements_length : (A.elements B R xs s hx hs t).length ≤ cap B.card t := by
  let := A.ambientEq
  exact (enumerate_length _ _).trans (A.batch_size B t hl)

end Layout
end GI.Position.Batches.Mixed
