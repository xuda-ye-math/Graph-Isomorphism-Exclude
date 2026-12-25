module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Bind

@[expose] public section

/-!
# The outer orbit sweep of a table

Start with the compressed whole group and visit every source row in
order. Each row returns its own solution on the original group. Its
compression and its intersection with the accumulator are part of the
update, including when the two rows lie in an orbit already visited.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.ShortRead GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Session

variable (x : Session) (hd : 1 ≤ x.d) (calls : Orbit.Family x.r x.R x.t)

def traversal : x.Sequence where
  n := x.t.rows
  initial := Orbit.start x.R
  step := Orbit.step hd calls
  loop := Orbit.loop hd calls
  nil _ := rfl
  cons _ _ _ := rfl

theorem compact (k : ℕ) : Compact x.s ((x.traversal hd calls).state x.f k) :=
  Orbit.loop_compact hd calls x.f _ _ (shrink_compact x.R (some (Tables.Input.whole x.R)))

end Session

variable {α : Type} {Γ : Context α} {x : α → Session}
    (hd : ∀ i, 1 ≤ (x i).d) (calls : ∀ i, Orbit.Family (x i).r (x i).R (x i).t)

theorem advance (j : ∀ i, Fin (x i).t.rows) (acc : ∀ i, (x i).Value)
    (value : Word Γ (fun i => (x i).reply (acc i)))
    (h : Ready Γ x (fun i => Orbit.step (hd i) (calls i) (j i) (acc i)))
    (row : Ready Γ x (fun i => calls i (j i)) → Executes Γ x (fun i => calls i (j i))) :
    Executes Γ x (fun i => Orbit.step (hd i) (calls i) (j i) (acc i)) := by
  let p := fun i => calls i (j i)
  let k := fun i z => (x i).meet (hd i) (acc i) (shrink (x i).R z)
  have before : Ready Γ x (fun i => (p i).bind (k i)) := h
  apply Executes.bind (k := k) (row (Ready.first (p := p) (k := k) before))
  intro β e seen
  have after := (Ready.next (p := p) (k := k) before).reindex e
  let z := fun i => (p (e i)).run (x (e i)).f
  let R := fun i => (x (e i)).R
  have hz := shrinkWord R z after.degree seen
  exact after.toBase.meet (fun i => hd (e i)) (fun i => acc (e i))
    (fun i => shrink (R i) (z i)) (value.reindex e) hz after.port

theorem combine (hn : Num Γ (fun i => (x i).t.rows))
    (ready : Ready Γ x (fun i => Orbit.combine (hd i) (calls i)))
    (row : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (x (e i)).t.rows, Num Δ (fun i => (j i).val) →
      Ready Δ (fun i => x (e i)) (fun i => calls (e i) (j i)) →
      Executes Δ (fun i => x (e i)) (fun i => calls (e i) (j i))) :
    Executes Γ x (fun i => Orbit.combine (hd i) (calls i)) := by
  let z := fun i => (x i).traversal (hd i) (calls i)
  apply ordered (x := x) z ready ready.toBase.start hn
    (fun i k _ => (x i).compact (hd i) (calls i) k)
  intro β Δ e inc j hj old step
  exact advance (x := fun i => x (e i)) (fun i => hd (e i))
    (fun i => calls (e i)) j (fun i => (z (e i)).state (x (e i)).f (j i).val)
    old step (row inc j hj)

end GI.Quartic.TableRAM
