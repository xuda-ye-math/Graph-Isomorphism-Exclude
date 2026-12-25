module

public import GIReduce.Position.Batches.Selection.Moving

@[expose] public section

/-!
# A bounded flag for every nontrivial perfect subgroup

Search the given generators for a moved position. If every position is
fixed, search for a nonidentity local coordinate. Faithfulness rules out
failure of both tests. Each image listed in this procedure has order at
most the larger of the local bound and the primitive exponential bound.
-/

namespace GI.Position.Batches.Selection

open WreathAction

universe u v
variable {S G : Type u} {T X : Type v} {P : Type*} [Group S] [Group G] [Group T]
  (w : S →* Wreath T X) (p : G →* S) (s : List G) (hs : listGroup s = ⊤)
  [Fintype X] [DecidableEq X] (xs : List X) (hx : ∀ x, x ∈ xs)

def outer := RightAction.ofPerm ((Wreath.projection T X).comp (w.comp p))

def moves (z : G × X) := decide ((outer w p).act z.2 z.1 ≠ z.2)

def moveWitness := (s ×ˢ xs).find? (moves w p)

omit [Fintype X] in
include hs hx in
theorem all_fixed (h : moveWitness w p s xs = none) (g : G) (x : X) :
    (w (p g)).outer x = x := by
  have he : listGroup s ≤ (outer w p).stabilizer x := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    by_contra hn
    exact List.find?_eq_none.mp h (y,x) (List.mem_product.mpr ⟨hy,hx x⟩) (decide_eq_true hn)
  exact (Equiv.Perm.inv_eq_iff_eq.mp (show (w (p g)).outer⁻¹ x = x from
    he (hs.symm ▸ Subgroup.mem_top g))).symm

def coordinate (h : moveWitness w p s xs = none) (x : X) : G →* T where
  toFun g := (w (p g)).base x
  map_one' := by simp
  map_mul' g k := by
    have he := Equiv.Perm.inv_eq_iff_eq.mpr (all_fixed w p s hs xs hx h g x).symm
    simp [he]

variable [DecidableEq T]

def nonzero (z : G × X) := decide ((w (p z.1)).base z.2 ≠ 1)

def localWitness := (s ×ˢ xs).find? (nonzero w p)

variable [Nontrivial G] (hw : Function.Injective w) (hi : Function.Injective p)

omit [Fintype X] in
include hs hx hw hi in
theorem detected (h : moveWitness w p s xs = none) (hl : localWitness w p s xs = none) : False := by
  have he : listGroup s ≤ (⊥ : Subgroup G) := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    change g = 1
    apply hi
    apply hw
    rw [map_one,map_one]
    apply Wreath.ext
    · funext x
      rw [Wreath.one_base]
      by_contra hn
      exact List.find?_eq_none.mp hl (g,x) (List.mem_product.mpr ⟨hg,hx x⟩) (decide_eq_true hn)
    · rw [Wreath.one_outer]
      exact Equiv.Perm.ext (all_fixed w p s hs xs hx h g)
  exact top_ne_bot (hs.symm.trans (bot_unique he))

variable [Finite S] [Finite G] [Group.IsPerfect G] [Fintype P] [DecidableEq P]
  (ρ : RightAction G P) (ps : List P) (hρ : Function.Injective ρ.toPerm)
  (hp : ∀ y, y ∈ ps) {cap : ℕ} (hc : 2^(97 * Nat.card X) ≤ cap)
  (hl : ∀ x, Nat.card (localMap w x).range ≤ cap)

def flagSearch : Supplied G cap :=
  match h : moveWitness w p s xs with
  | some z => moving (outer w p) s hs z.2 ρ ps hρ hp hc z.1
      (of_decide_eq_true (List.find?_some (p := moves w p) h))
  | none =>
    match he : localWitness w p s xs with
    | none => (detected w p s hs xs hx hw hi h he).elim
    | some z =>
      let q := coordinate w p s hs xs hx h z.2
      have hn : Nontrivial q.range := (Subgroup.nontrivial_iff_exists_ne_one _).mpr
        ⟨q z.1,⟨z.1,rfl⟩,of_decide_eq_true (List.find?_some (p := nonzero w p) he)⟩
      have hm : q.range ≤ (localMap w z.2).range := by
        rintro _ ⟨g,rfl⟩
        exact ⟨⟨p g,all_fixed w p s hs xs hx h g z.2⟩,rfl⟩
      let _ : Finite (localMap w z.2).range :=
        Finite.of_surjective _ (localMap w z.2).rangeRestrict_surjective
      bounded s hs q hn ((Subgroup.card_le_of_le hm).trans (hl z.2))

end GI.Position.Batches.Selection
