module

public import Isomorphism.SingleExponential.Auxiliary.Components.Install
public import Isomorphism.SingleExponential.Auxiliary.Components.Size

@[expose] public section

/-!
# Positive entries on a failed orbit

A singleton orbit uses the original group. A larger orbit uses the
source stabilizer of each row and one actual movement to the chosen
column. The dimension and the ambient storage are charged separately.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] [DecidableEq W] (q : Comparison p G X W) (o : q.Orbit)
    (hf : q.Failed o) (i j : o.Index)

abbrev transporter := o.representative q.gens q.top i j

def movement : o.Movement i j :=
  ⟨_,o.moves q.gens q.top i j,_,_,q.allowed q.P _,q.allowed q.R _⟩

abbrev start : q.space (o.addr i) :=
  ⟨o.value q.x.val i,q.invariant.cut_mem (o.addr i) q.x.property⟩

abbrev destination : q.space (o.addr i) :=
  ⟨(q.movement o i j).target q.y.val,(q.movement o i j).target_mem q.invariant q.y.property⟩

def cell : Entry :=
  q.install (o.K i).subtype (o.addr i) (fun g => o.fixed i g.property)
    (o.K i).subtype_injective (o.gens q.gens q.top i) (o.gens_top q.gens q.top i)
    (q.start o i) (q.destination o i j) (q.positive o hf i)

theorem cell_goal : (q.cell o hf i j).goal = (q.movement o i j).localSet q.x.val q.y.val :=
  q.system_iff _ _ _

theorem cell_degree : (q.cell o hf i j).degree = Fintype.card X := rfl

theorem cell_bound : o.count * (q.cell o hf i j).dimension ≤ q.dimension :=
  q.bound o i

variable {m : ℕ} (ht : 2 ≤ o.count) (hm : q.dimension ≤ m) (room : q.ambient.1 ≤ m^4)

def pending : Pending where
  e := q.cell o hf i j
  parent := m
  orbit := o.count
  ht := ht
  small := q.cost o i hm
  room := room.trans (by
    by_cases h : m = 0
    · simp [h]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide))

theorem saving :
    o.count * (q.pending o hf i j ht hm room).delayed.M^16 ≤ (8*m)^16 :=
  entries.saving (q.pending o hf i j ht hm room)

omit [DecidableEq G] in
theorem proper (ht : 2 ≤ o.count) : o.K i < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  have h := o.index i
  rw [he,Subgroup.index_top] at h
  omega

variable (hs : o.count = 1)

omit [DecidableEq G] in
include hs in
theorem unique (j : o.Index) : j = i := by
  apply Fin.ext
  have a : i.val < o.count := i.isLt
  have b : j.val < o.count := j.isLt
  omega

omit [DecidableEq G] in
include hs in
theorem fixes (g : G) : (motion q.P q.R).act (o.addr i) g = o.addr i :=
  (o.carries i g).trans (congrArg o.addr (q.unique o i hs (o.action.act i g)))

def single : Entry :=
  q.install (MonoidHom.id G) (o.addr i) (q.fixes o i hs) Function.injective_id q.gens q.top
    (q.start o i) ⟨o.value q.y.val i,q.invariant.cut_mem (o.addr i) q.y.property⟩
    (q.positive o hf i)

theorem single_goal : (q.single o hf i hs).goal = o.joint q.x.val q.y.val := by
  apply (q.system_iff (MonoidHom.id G) (o.value q.x.val i) (o.value q.y.val i)).trans
  ext g
  rw [reindex_iff]
  change g ∈ solutions q.P q.R (o.value q.x.val i) (o.value q.y.val i) ↔
    ∀ j, g ∈ o.table q.x.val q.y.val j (o.action.act j g)
  have he := q.unique o i hs (o.action.act i g)
  constructor
  · intro h j
    rw [q.unique o i hs j,he]
    exact ⟨he,h⟩
  intro h
  have a := h i
  rw [he] at a
  exact a.2

theorem single_bound : (q.single o hf i hs).dimension ≤ q.dimension := by
  have h := q.bound o i
  rw [hs,one_mul] at h
  exact h

theorem single_proper : (q.single o hf i hs).goal ≠ Set.univ :=
  fun h => hf ((q.single_goal o hf i hs).symm.trans h)

end Comparison
end GI.RAM.Auxiliary.SingleExponential.Components
