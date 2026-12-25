module

public import Isomorphism.LogSquared.ExplicitRAM.Pair
public import Isomorphism.LogSquared.ExplicitRAM.Strings

@[expose] public section

/-!
# A single tag dispatcher for the external input

Only the first two bits of the suffix are inspected. Branch evidence
is used to specialize the formula proof and never supplied to the program.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}


section
variable {m : ℕ} {C : Cover (Fin m)} (q : Request C)

def first := (body C q).headD false = true
def second := ((body C q).drop 1).headD false = true

theorem first_off (h : ¬first q) : ∃ a b, q = .intersection a b := by
  cases q with
  | intersection a b => exact ⟨a,b,rfl⟩
  | table | strings => exact (h rfl).elim

theorem second_off (h : first q) (g : ¬second q) :
    ∃ n ρ u law, q = .table n ρ u law := by
  cases q with
  | intersection => cases h
  | table n ρ u law => exact ⟨n,ρ,u,law,rfl⟩
  | strings => exact (g rfl).elim

theorem both_on (h : first q) (g : second q) :
    ∃ n ρ a b, q = .strings n ρ a b := by
  cases q with
  | intersection => cases h
  | table => cases g
  | strings n ρ a b => exact ⟨n,ρ,a,b,rfl⟩

end

variable {d : α → ℕ} {q : ∀ i, Request (c i)}

theorem Given.other (h : Given Γ c) (hw : Word Γ (fun i => body (c i) (q i)))
    (h₁ : ∀ i, first (q i)) :
    Word Γ (fun i => packet (d i) (c i) (q i)) := by
  let P := fun i => second (q i)
  refine cases_word (P := P) (headBit (hw.drop (Num.const _ 1))) ?_ ?_
  · let f := @Subtype.val α P
    choose m r a b eq using fun i : Subtype P => both_on (q i.val) (h₁ i.val) i.property
    have H := (h.pull f).strings (d := d ∘ f) (ρ := r) (a := a) (b := b)
      ((hw.reindex f).congr fun i => congrArg (body (c i.val)) (eq i))
    exact H.congr fun i => congrArg (packet (d i.val) (c i.val)) (eq i).symm
  · let f := @Subtype.val α (fun i => ¬P i)
    choose m r u law eq using fun i : {i // ¬P i} => second_off (q i.val) (h₁ i.val) i.property
    have H := (h.pull f).table (d := d ∘ f) (ρ := r) (u := u) (law := law)
      ((hw.reindex f).congr fun i => congrArg (body (c i.val)) (eq i))
    exact H.congr fun i => congrArg (packet (d i.val) (c i.val)) (eq i).symm

theorem Given.dispatch (h : Given Γ c) (hw : Word Γ (fun i => body (c i) (q i))) :
    Word Γ (fun i => packet (d i) (c i) (q i)) := by
  let P := fun i => first (q i)
  refine cases_word (P := P) (headBit hw) ?_ ?_
  · let f := @Subtype.val α P
    exact (h.pull f).other (d := d ∘ f) (q := fun i => q (f i)) (hw.reindex f) (fun i => i.property)
  · let f := @Subtype.val α (fun i => ¬P i)
    choose a b eq using fun i : {i // ¬P i} => first_off (q i.val) i.property
    have H := (h.pull f).pair (d := d ∘ f) (a := a) (b := b)
      ((hw.reindex f).congr fun i => congrArg (body (c i.val)) (eq i))
    exact H.congr fun i => congrArg (packet (d i.val) (c i.val)) (eq i).symm

end GI.LogSquared.Explicit.Wire
end
