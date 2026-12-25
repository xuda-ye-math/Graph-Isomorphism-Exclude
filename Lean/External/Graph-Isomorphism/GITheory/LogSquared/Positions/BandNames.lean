module

public import GITheory.LogSquared.Positions.BandSum

@[expose] public section

/-!
# One binary coordinate per light name covers zero-dimensional local actions
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.FiniteAlgebra GI.Position GI.Position.WreathAction Module
variable {G U X : Type} [Group G] [Group U] [Fintype X] {f : G →* Wreath U X}

namespace Band
variable (f) in
def names : Band f where
  E := ZMod 2
  V := ZMod 2
  cells := Finset.univ
  closed _ _ := by simp
  localAction :=
    { act := fun _ => LinearMap.id
      act_one := fun _ => rfl
      act_mul := fun _ _ _ => rfl }

variable {D : Type} (B : D → Band f)

def withNames : Option D → Band f
  | none => names f
  | some i => B i

abbrev induced := packed (withNames B)

theorem dimensions [Fintype D] :
    (induced B).dimensions = Fintype.card X + (packed B).dimensions := by
  rw [induced,dimension,Fintype.sum_option,dimension]
  change (Finset.univ : Finset X).card * finrank (ZMod 2) (ZMod 2) + _ = _
  rw [Module.finrank_self,mul_one,Finset.card_univ]
  rfl

variable [DecidableEq X] {u : ℕ}

theorem names_size (f : G →* Wreath U X) (hx : Fintype.card X ≤ u) :
    Nat.card (names f).pure ≤ 2^level u := by
  apply small _ (w := 1)
  · exact Finset.card_univ.le.trans hx
  · change Nat.card (ZMod 2) ≤ 2^1
    rw [Nat.card_eq_fintype_card,ZMod.card,pow_one]
  exact Nat.clog_pos (by decide) (by omega)

theorem detect
    (hd : ∀ g x, (f g).outer x = x → (f g).base x ≠ 1 → ∃ i, (B i).Seen g x)
    (g : G) (x : X) (hg : g ∉ idle f x) : ∃ i, (withNames B i).Seen g x := by
  by_cases hx : (f g).outer x = x
  · obtain ⟨i,hi⟩ := hd g x hx (fun he => hg ((idle_iff f).mpr ⟨hx,he⟩))
    exact ⟨some i,hi⟩
  exact ⟨none,(names f).moving (x := ⟨x,Finset.mem_univ _⟩) hx (1 : ZMod 2)
    (show (1 : ZMod 2) ≠ 0 from one_ne_zero)⟩

theorem control [Fintype D] (hx : Fintype.card X ≤ u)
    (hs : ∀ i, Nat.card (B i).pure ≤ 2^level u)
    (hl : ∀ x, Nat.card (localMap f x).range ≤ 2^(level u ^ 2))
    (hd : ∀ g x, (f g).outer x = x → (f g).base x ≠ 1 → ∃ i, (B i).Seen g x) :
    Control (induced B) f (level u) := by
  refine (fibers (withNames B) ?_ (detect B hd)).control (inputs hx (Nat.zero_le _)).2.1 hl
  rintro (_|i)
  · exact names_size f hx
  exact hs i

end Band
end Mixed

end GI.LogSquared.Positions
end

