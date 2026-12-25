module

public import Isomorphism.SingleExponential.Auxiliary.Components.Grid
public import Isomorphism.SingleExponential.Auxiliary.Components.Return
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Sending a translated movement by its position

The prefix length determines the next movement. Both its permutation
and its calibrated matrices use the original label numbering. Its
frame uses the original forest and the identity translate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

namespace Round

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {w : α → Site} {a : ∀ i, Round (w i)} {c : ℕ} {f : entries.Steps c}

structure Ready (Γ : Context α) (a : ∀ i, Round (w i)) : Prop where
  rows : Num Γ (fun i => (a i).o.count)
  labels : PermList Γ (fun i => (a i).q.gens.map (a i).q.u)
  action : PermList Γ (fun i => (a i).q.gens.map (a i).o.action.toPerm)
  atPair : ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ j k : ∀ i, (a (g i)).o.Index, Num Δ (fun i => (j i).val) → Num Δ (fun i => (k i).val) →
      Scan.Table Δ (fun i => (a (g i)).q.u
        ((a (g i)).q.transporter (a (g i)).o (j i) (k i))) ∧
      Read Δ (fun i => ((a (g i)).task (j i) (k i)).e)

namespace Ready

variable (h : Ready Γ a)
include h

theorem weaken {g : β → α} (j : Inclusion Γ Δ g) :
    Ready (w := w ∘ g) Δ (fun i => a (g i)) where
  rows := h.rows.weaken j
  labels := Word.weaken h.labels j
  action := Word.weaken h.action j
  atPair k := h.atPair (g := g ∘ _) ⟨k.port ∘ j.port,fun t i =>
    (k.value (j.port t) i).trans (j.value t _)⟩

theorem reindex (g : β → α) : Ready (w := w ∘ g) (Γ.reindex g) (fun i => a (g i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem position (k : ∀ i, (a i).Slot) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((a i).position (k i)).1.val) ∧
    Num Γ (fun i => ((a i).position (k i)).2.val) := by
  have hd := Atom.Prime.divide hk h.rows
  exact ⟨hd,(hk.sub (h.rows.mul hd)).congr fun i => Nat.mod_eq_sub_mul_div.symm⟩

theorem requested (k : ∀ i, (a i).Slot) (hk : Num Γ (fun i => (k i).val)) :
    Read Γ (fun i => ((a i).task ((a i).position (k i)).1 ((a i).position (k i)).2).e) :=
  (h.atPair (g := id) ⟨id,fun _ _ => rfl⟩ _ _ (h.position k hk).1 (h.position k hk).2).2

theorem send (v : Visible (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x))
    (k : ∀ i, (a i).Slot) (hk : Num Γ (fun i => (k i).val)) :
    Visible (entries.encoding f) Γ (fun i => ((a i).issue
      ((a i).position (k i)).1 ((a i).position (k i)).2 c).val) := by
  have u := h.requested k hk
  refine ⟨v.degree,v.budget,(Word.bit Γ true).append u.payload,v.forest,?_⟩
  apply ((Word.bit Γ true).append (Word.append u.labels (Scan.Table.identity v.degree))).congr
  intro i
  let e := ((a i).task ((a i).position (k i)).1 ((a i).position (k i)).2).e
  change _ = true :: ((Codec.permutation _).list.put (e.listed.map e.u) ++
    (Codec.permutation _).put (e.u 1))
  rw [map_one]
  rfl

end Ready
end Round
end GI.RAM.Auxiliary.SingleExponential.Components
