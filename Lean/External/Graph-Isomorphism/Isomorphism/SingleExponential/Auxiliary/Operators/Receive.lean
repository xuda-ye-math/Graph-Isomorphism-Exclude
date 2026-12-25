module

public import Isomorphism.SingleExponential.Auxiliary.Operators.DomainMask
public import Isomorphism.SingleExponential.Auxiliary.Operators.Send

@[expose] public section

/-!
# Returning a necessary restriction from a smaller domain

Recover the original labels of the representative and subgroup
generators. Adjoin all generators of the omitted factors. The
absence bit is preserved, including on an empty projected answer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

open GI.Position.BudgetTest

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {k : α → ℕ} {d : ∀ i, Forest.Display (f i) (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

section

variable {G : α → Type} [∀ i, Group (G i)] {s n p : α → ℕ}
    {S : ∀ i, Set (G i)}

structure Ready (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (s i))
    (z : ∀ i, Smaller (S i) (s i) (n i) (p i)) : Prop where
  read : Double.Read Γ (fun i => (z i).job)
  degree : Num Γ (fun i => (z i).job.degree)
  budget : Num Γ (fun i => 2 ^ (z i).job.degree)
  receive : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ t : ∀ j, (z (e j)).job.q.Reply,
      Word Δ (fun j => Solvable.reply (z (e j)).job.u (t j).answer) →
      Word Δ (fun j => Solvable.reply (u (e j)) ((z (e j)).convert (t j)).answer)

theorem smaller_budget (z : ∀ i, Smaller (S i) (s i) (n i) (p i))
    (hb : Num Γ (fun i => 2 ^ s i)) (hd : Num Γ (fun i => (z i).job.degree)) :
    Num Γ (fun i => 2 ^ (z i).job.degree) := by
  apply (Cap.capped hb hd).congr
  intro i
  apply min_eq_right
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have := (z i).size
  omega

end

namespace Domain

variable (v : Domain Γ d r) (w : Domain Γ d (fun i => (r i)ᶜ))
    (hs : Num Γ (fun i => (q i).degree))
    (hl : PermList Γ (fun i => (f i).localList.map (ordered (f i))))
include v w hs hl

theorem receive (t : ∀ i, Option (GeneratorCoset ((d i).parts.block (r i))))
    (ht : Word Γ (fun i => Solvable.reply (restricted (d i) (r i)) (t i))) :
    Word Γ (fun i => Solvable.reply (ordered (f i))
      (expand (d i).parts (r i) (f i).localList (t i))) := by
  let u := fun i => extended (d i) (r i)
  have z : Word Γ (fun i => Solvable.reply (u i) (t i)) := (convert v hs hl).reply t ht
  obtain ⟨gens,rep⟩ := Solvable.parts u t hs z
  have all := gens.append (original w hs hl)
  apply (Word.iteEq (Solvable.absent u t z) (Num.const _ 1) (Word.bit _ false)
    ((Word.bit _ true).append (Word.append all rep))).congr
  intro i
  dsimp only
  cases t i with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some a =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none a))]
    simp only [expand,Solvable.reply,Solvable.generators,Solvable.representative,
      GeneratorCoset.project,
      Option.map_some,Option.getD_some,Parts.expand,Forest.Display.gens,
      List.map_append,List.map_map]
    rfl

end Domain
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
