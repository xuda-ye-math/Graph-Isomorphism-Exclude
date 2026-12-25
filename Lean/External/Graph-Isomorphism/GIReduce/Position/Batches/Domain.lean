module

public import GIReduce.Position.Batches.Regular
public import GIReduce.Position.Batches.Selection

@[expose] public section

/-!
# Faithful domains for different kinds of positions

A position has a distinguished point whose stabilizer is exactly the
trivial-fixation subgroup. The permutation degree need not be a product
of all the local orders. Passing to a subgroup does not change the
domain or anchors.
-/

namespace GI.Position.Batches

open WreathAction

universe v

variable {S H P : Type*} [Group S] [Group H] {X G : Type v} [Group G]

structure Domain (w : H →* Wreath G X) (P : Type*) where
  action : RightAction H P
  injective : Function.Injective action.toPerm
  anchor : X → P
  exact : ∀ i, (slots w).idle i = action.stabilizer (anchor i)
  points : List P
  complete : ∀ p, p ∈ points

namespace Domain

variable {w : H →* Wreath G X} (R : Domain w P)

def restrict (p : S →* H) (hp : Function.Injective p) : Domain (w.comp p) P where
  action := R.action.comap p
  injective := by
    intro x y he
    apply hp
    apply R.injective
    ext z
    have he' := congrArg (fun a : Equiv.Perm P => a z) he
    simp only [RightAction.toPerm_apply,RightAction.comap_act,map_inv] at he'
    exact he'
  anchor := R.anchor
  exact i := by
    ext g
    change g ∈ idle (w.comp p) i ↔ p g ∈ R.action.stabilizer (R.anchor i)
    rw [idle_iff,← R.exact]
    exact (idle_iff w).symm
  points := R.points
  complete := R.complete

def regularDomain (hw : Function.Injective w) (xs : List X) (gs : List G)
    (hx : ∀ x, x ∈ xs) (hg : ∀ g, g ∈ gs) : Domain w (X × G) where
  action := domains w
  injective := domains_faithful w hw
  anchor := Batches.anchor G
  exact := regular_idle w
  points := xs ×ˢ gs
  complete p := List.mem_product.mpr ⟨hx p.1,hg p.2⟩

variable [Fintype P] [Fintype X] {t : ℕ}

abbrev Selected (w : H →* Wreath G X) (P : Type*) [Fintype P] (t : ℕ) :=
  Selection ((slots w).kernel t) (2^(245*Fintype.card X)) (Nat.card P * Nat.card P)

include R in
theorem exists_selected (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t) : Nonempty (Selected w P t) := by
  let : Finite H := Finite.of_injective _ R.injective
  exact selection_exists _ (card_le_degree_pow _ R.injective) ht hx hl

variable [DecidableEq H] [DecidableEq P] [DecidableEq X]

def compute (xs : List X) (s : List H) (t : ℕ) : List H :=
  kernelList xs t R.action R.anchor s R.points

theorem compute_correct (xs : List X) (s : List H) (hx : ∀ i, i ∈ xs) (hs : listGroup s = ⊤) :
    listGroup (R.compute xs s t) = (slots w).kernel t :=
  kernelList_correct _ _ _ _ _ _ _ R.exact hx R.injective hs R.complete

end Domain

end GI.Position.Batches
