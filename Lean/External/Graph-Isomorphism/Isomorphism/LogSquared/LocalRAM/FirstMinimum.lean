module

public import Isomorphism.LogSquared.LocalRAM.ClassSizes

@[expose] public section

/-!
# The prescribed tag is the first nonidentity minimum

The fallback in the right fold cannot change the answer when it
occurs in the table. This removes the need to compute a second
numbering just to initialize the fold.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

namespace Tag
open GI.LogSquared.ShortClass

variable {T : Type} [Group T] [DecidableEq T] (u : List T) (x : T)

theorem first (l : List T) (P : T → Bool)
    (wins : ∀ t ∈ l, P t = true ↔ t ≠ 1 ∧ ShortClass.length u t ≤ ShortClass.length u (ShortClass.choose u x l)) :
    (l.find? P).getD x = ShortClass.choose u x l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t ≠ 1 ∧ ShortClass.length u t ≤ ShortClass.length u (ShortClass.choose u x l)
    · have e : ShortClass.choose u x (t :: l) = t := by rw [ShortClass.choose,ite_eq_left h]
      have p := (wins t List.mem_cons_self).2 ⟨h.1,by rw [e]⟩
      simp [e,p]
    have e : ShortClass.choose u x (t :: l) = ShortClass.choose u x l := by rw [ShortClass.choose,ite_eq_right h]
    rw [e] at wins ⊢
    have p : P t ≠ true := fun hp => h ((wins t List.mem_cons_self).1 hp)
    simp only [List.find?_cons,Bool.eq_false_iff.mpr p]
    exact ih fun z hz => wins z (List.mem_cons_of_mem _ hz)

def winner (t : T) := decide (t ≠ 1 ∧ ∀ z ∈ u, z ≠ 1 → ShortClass.length u t ≤ ShortClass.length u z)

theorem winner_iff (t : T) : winner u t = true ↔
    t ≠ 1 ∧ ∀ z ∈ u, z ≠ 1 → ShortClass.length u t ≤ ShortClass.length u z :=
  decide_eq_true_iff

theorem chosen (hx : x ≠ 1) (full : ∀ t, t ∈ u) :
    u.find? (winner u) = some (ShortClass.choose u x u) := by
  have he (t : T) (_ht : t ∈ u) : winner u t = true ↔
      t ≠ 1 ∧ ShortClass.length u t ≤ ShortClass.length u (ShortClass.choose u x u) := by
    rw [winner_iff]
    exact ⟨fun h => ⟨h.1,h.2 _ (full _) (ShortClass.valid u hx _)⟩,
      fun h => ⟨h.1,fun _ hq hn => h.2.trans (ShortClass.minimal u x hn hq)⟩⟩
  have eq := first u x u _ he
  cases hw : u.find? (winner u) with
  | none =>
    have hit := (he _ (full (ShortClass.choose u x u))).2 ⟨ShortClass.valid u hx _,le_rfl⟩
    exact (List.find?_eq_none.mp hw _ (full _) hit).elim
  | some y =>
    rw [hw] at eq
    exact congrArg some eq

end Tag

end Bilateral
end GI.LogSquared.Wide.Wire
end
