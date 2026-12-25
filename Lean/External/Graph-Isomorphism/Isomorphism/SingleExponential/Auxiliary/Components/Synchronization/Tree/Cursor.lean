module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Resident
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Position
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Data

@[expose] public section

/-!
# A deterministic upward scan with one row record

A successful nonroot test advances to the parent. A failure or a root
freezes the record. After as many steps as the depth, the last test
and all the data for its two possible continuations are available.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.RAM.Quartic.Aligned.Common

open GI.Auxiliary.SingleExponential.Components.Synchronization


section

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] [Finite W] {d : Hand}
    {q : Comparison p G X W} {A : Demand q.P q.R q.x.val q.y.val d} {hs : 1 ≤ Fintype.card X}

structure Cursor (q : Comparison p G X W) (A : Demand q.P q.R q.x.val q.y.val d)
    (hs : 1 ≤ Fintype.card X) where
  pos : Position q A hs
  rows : Resident A pos.E

namespace Cursor

def start (q : Comparison p G X W) {A : Demand q.P q.R q.x.val q.y.val d}
    (hs : 1 ≤ Fintype.card X) (lin : A.Linear) : Cursor q A hs where
  pos := Position.start q A hs
  rows := Resident.ofPull lin (scanNode q A (scanDepth q A hs).val).K_le_leafStab

variable (z : Cursor q A hs)

abbrev node := scanNode q A z.pos.r

theorem root_of_zero (h : z.pos.r = 0) : z.node.deck.J = centerStab A := by
  change (scanNode q A z.pos.r).H = _
  rw [h]
  rfl

variable [DecidableEq G]

def below := z.rows.below q z.pos.unit z.node.deck_unitBase z.pos.smaller z.node.hH_le

def Passes : Prop := z.rows.Passes q (D := z.node.deck) z.pos.unit z.node.hH_le

def Live : Prop := 0 < z.pos.r ∧ z.Passes

def advance (h : z.Live) : Cursor q A hs where
  pos := z.pos.next h.1
  rows := z.rows.ofLift q (D := z.node.deck) z.pos.unit z.node.hH_le h.2

open scoped Classical in
def step := if h : z.Live then z.advance h else z

theorem down (h : z.Live) : z.step.pos.r + 1 = z.pos.r := by
  rw [step, dite_eq_left h]
  exact Nat.sub_add_cancel h.1

theorem previous (h : z.step.Live) : z.Live := by
  by_contra hn
  rw [step, dite_eq_right hn] at h
  exact hn h

def walk : ℕ → Cursor q A hs
  | 0 => z
  | n+1 => (walk n).step

private theorem haltByDepth (u : ℕ → ℕ) (live : ℕ → Prop)
    (step : ∀ i, live i → u (i+1) + 1 = u i)
    (earlier : ∀ i, live (i+1) → live i) (n : ℕ) (hn : u 0 ≤ n) : ¬ live n := by
  intro h
  have key : ∀ m, live m → u m + m = u 0 := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (earlier k hk)
      have h2 := step k (earlier k hk)
      omega
  have h3 := key n h
  have h4 := step n h
  omega

def final := z.walk (scanDepth q A hs).val

theorem stopped : ¬ z.final.Live :=
  haltByDepth (fun i => (z.walk i).pos.r) (fun i => (z.walk i).Live)
    (fun i => (z.walk i).down) (fun i => (z.walk i).previous) _ z.pos.hr

theorem root_of_pass (h : ¬ z.Live) (hp : z.Passes) : z.node.deck.J = centerStab A :=
  z.root_of_zero (Nat.eq_zero_of_not_pos fun hr => h ⟨hr, hp⟩)

def lifted (hp : z.Passes) := z.rows.lift q (D := z.node.deck) z.pos.unit z.node.hH_le hp

theorem successful (h : ¬ z.Live) (hp : z.Passes) :
    Common.Successful (z.lifted hp).rules q.gens :=
  liftDemandDet_common_successful _ _ _ _ _ _ _
    ((z.root_of_pass h hp).trans (z.rows.tests_center q z.pos.unit).symm)

end Cursor
end

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
