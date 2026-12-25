module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Exit

@[expose] public section

/-!
# Reading and advancing the level record

Upon replay the integer at the head selects both decks. All remaining
information about the current rows comes from the bounded record that
follows it. The test bit and the lifted record use the same row spaces.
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


namespace Cursor

section

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] [Finite W] {d : Hand}
    {q : Comparison p G X W} {A : Demand q.P q.R q.x.val q.y.val d} {hs : 1 ≤ Fintype.card X}

def capacity (q : Comparison p G X W) (A : Demand q.P q.R q.x.val q.y.val d) :=
  A.n + 1 + recordCap (Fintype.card X) p (A.n ^ 2) A.size q.gens.length

variable [DecidableEq G] (z : Cursor q A hs)

def bits : Bits := Codec.nat.put z.pos.r ++ record q z.rows.raw

theorem length : z.bits.length ≤ capacity q A := by
  have h := record_length q z.rows.raw (n := A.n ^ 2) z.pos.size
  rw [z.rows.size z.pos.unit] at h
  rw [bits, List.length_append, Codec.nat_length]
  exact Nat.add_le_add (Nat.succ_le_succ (z.pos.hr.trans (scanDepth q A hs).isLt.le)) h

end

section

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    [∀ i, DecidableEq (G i)] {hs : ∀ i, 1 ≤ Fintype.card (X i)}

omit [∀ i, Finite (G i)] [∀ i, DecidableEq (G i)] in
theorem cap_num (h : Listed Γ q d A) :
    Num Γ (fun i => capacity (q i) (A i)) :=
  (h.action.count.add (Num.const _ 1)).add
    (recordCap_num h.known.degree h.known.algebra.prime (Locate.power h.action.count 2)
      (skeleton h).size (Atom.Probe.count (l := fun i => (q i).gens)
        (f := fun i => (q i).u) h.known.labels))

theorem initial (h : Listed Γ q d A) (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i)) (lin : ∀ i, (A i).Linear) :
    Word Γ (fun i => (start (q i) (hs i) (lin i)).bits) := by
  have dep := treeDepthNum h hb hs largeLevelC (by decide)
  have de := treeLeafDeckDisplay h hb largeLevelC (by decide)
    (fun i => (scanDepth (q i) (A i) (hs i)).val) dep
  exact dep.put.append (record_shown
    (listedPullbackDemand h de (fun i => NodeState.K_le_leafStab _)))

variable (z : ∀ i, Cursor (q i) (A i) (hs i))

structure Read (Γ : Context α) : Prop where
  level : Num Γ (fun i => (z i).pos.r)
  children : CoverRAM.Display Γ (fun i => (q i).u) (fun i => (z i).pos.E)
  parents : CoverRAM.Display Γ (fun i => (q i).u) (fun i => (z i).node.deck)
  rows : Listed Γ q d (fun i => (z i).below.child)

theorem read (h : Listed Γ q d A) (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (w : Word Γ (fun i => (z i).bits)) : Read z Γ := by
  have a := First.Labels.readNat w
  have de := Position.display (fun i => (z i).pos) h hb a.1
  exact ⟨a.1, de, treeDeckDisplay h hb largeLevelC (by decide) _ a.1,
    Resident.read (fun i => (z i).rows) h de a.2⟩

variable {z}

theorem Read.proj (h : Read z Γ) : ProjMap Γ (fun i => (z i).below.proj) :=
  deckProjMap h.children h.parents

private theorem lt_num {b c : α → ℕ} (hb : Num Γ b) (hc : Num Γ c) :
    Num Γ (fun i => bit (b i < c i)) := by
  apply (hb.iteLt hc (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  by_cases h : b i < c i <;> simp [bit, h]

theorem Read.small (a : Read z Γ) (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) :
    Num Γ (fun i => bit (z i).Small) :=
  bit_and (bit_isZero a.level) (lt_num (rootCentersNum h) (expBudgetNum hb largeLevelC))

abbrev Tested (Γ : Context α) (z : ∀ i, Cursor (q i) (A i) (hs i)) :=
  Arrows.Visible Γ q d (fun i => (z i).below.child) (fun i => (z i).rows.tests (q i))

theorem Read.passes (h : Read z Γ) (v : Tested Γ z) :
    Num Γ (fun i => bit (z i).Passes) :=
  deckLevelSuccessfulBit v.listed h.parents
    (fun i => (z i).rows.admits (q i) (z i).pos.unit (z i).node.hH_le)

theorem Read.live (h : Read z Γ) (v : Tested Γ z) :
    Num Γ (fun i => bit (z i).Live) :=
  bit_and (lt_num (Num.const _ 0) h.level) (h.passes v)

theorem Read.lifted (h : Read z Γ) (v : Tested Γ z) (hp : ∀ i, (z i).Passes) :
    Listed Γ q d (fun i => (z i).lifted (hp i)) :=
  listedLiftDemandDet v.listed h.parents
    (fun i => (z i).rows.admits (q i) (z i).pos.unit (z i).node.hH_le) hp

theorem Read.weaken (h : Read z Γ) {e : β → α} (f : Inclusion Γ Δ e) :
    Read (fun i => z (e i)) Δ :=
  ⟨h.level.weaken f, h.children.weaken f, h.parents.weaken f, h.rows.weaken f⟩

theorem Read.step (h : Read z Γ) (v : Tested Γ z) (w : Word Γ (fun i => (z i).bits)) :
    Word Γ (fun i => (z i).step.bits) := by
  apply cases_word (P := fun i => (z i).Live) (h.live v)
  · let e := @Subtype.val α (fun i => (z i).Live)
    have f : Inclusion Γ (Γ.reindex e) e := ⟨id, fun _ _ => rfl⟩
    have next := (h.weaken f).lifted (v.weaken f) (fun i => i.property.2)
    have lev := (h.level.reindex e).sub (Num.const _ 1)
    apply (lev.put.append (record_shown next)).congr
    intro i
    rw [Cursor.step, dite_eq_left i.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬(z i).Live)
    exact (w.reindex e).congr fun i => by
      rw [Cursor.step, dite_eq_right i.property]
      rfl

end
end Cursor

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
