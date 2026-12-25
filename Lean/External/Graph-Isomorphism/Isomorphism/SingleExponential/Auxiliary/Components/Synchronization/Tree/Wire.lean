module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Tree.Resection
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Rows
public import Isomorphism.SingleExponential.Auxiliary.Components.Lift
public import GIMachine.Perm.Compose

@[expose] public section

/-!
# Bounded row words and the source bundle

The permutation label determines at which row the next correction is
read. It is stored alongside exactly one corner word per occurrence.
The words have a bound independent of the number of products already
formed during the stabilizer-chain computation.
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

def rowWords {n : ℕ} (f : Fin n → Bits) : Bits := Aligned.Common.fields (List.ofFn f)

def rowsCap (n m : ℕ) : ℕ := n * (2 * m + 1)

private theorem boundedFields (l : List Bits) (m : ℕ) (h : ∀ b ∈ l, b.length ≤ m) :
    (Aligned.Common.fields l).length ≤ rowsCap l.length m := by
  induction l with
  | nil => simp [Aligned.Common.fields, rowsCap]
  | cons x l ih =>
    change (Driver.frame x ++ Aligned.Common.fields l).length ≤ (l.length + 1) * (2 * m + 1)
    rw [List.length_append, Driver.frame_length, Nat.succ_mul l.length, Nat.add_comm (l.length * _)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h x (by simp))) _)
      (ih fun b hb => h b (List.mem_cons_of_mem x hb))

theorem rowWords_length {n m : ℕ} {f : Fin n → Bits} (h : ∀ i, (f i).length ≤ m) :
    (rowWords f).length ≤ rowsCap n m := by
  have hw := boundedFields (List.ofFn f) m (by
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact h i)
  rwa [List.length_ofFn] at hw

section
variable {α : Type} {Γ : Context α} {n m : α → ℕ} {f : ∀ i, Fin (n i) → Bits}

theorem rowsCap_num (hn : Num Γ n) (hm : Num Γ m) : Num Γ (fun i => rowsCap (n i) (m i)) :=
  hn.mul (((Num.const Γ 2).mul hm).add (Num.const Γ 1))

theorem unpackRow (h : Word Γ (fun i => rowWords (f i)))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => f i (j i)) := by
  apply (Fields.read_word h hj).congr
  intro i
  rw [rowWords, Fields.read_fields _ _ (by simp), List.getElem_ofFn]

end

section
variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] [Finite W] {d : Hand}
    (q : Comparison p G X W) (A : Demand q.P q.R q.x.val q.y.val d)

def rowCap (p m : ℕ) := m + 1 + m * p

theorem corner_width (j : A.Index) :
    (q.localBasis d (A.c j)).1 = A.size := by
  have h := A.common j
  rw [finrank_eq_card_basis (q.localBasis d (A.c j)).2, Fintype.card_fin] at h
  exact h

theorem corner_length (j : A.Index) (x : Corner (A.c j)) :
    (vector (q.localBasis d (A.c j)).2 x).length ≤ rowCap p A.size := by
  let b := (q.localBasis d (A.c j)).2
  have h := Coeff.vector_length (Coordinates.fromBasis b).tests (fun c => c x)
  have he : (Coordinates.fromBasis b).tests.length = A.size := by
    simp only [b, Coordinates.fromBasis, List.length_map, List.length_finRange, corner_width q A j]
  rw [he] at h
  exact h

def bundleWord (a : A.rules.Bundle) : Bits :=
  First.Labels.pair ((Codec.permutation _).put (q.u a.g))
    (rowWords (fun z => vector (q.localBasis d (A.c z)).2 (a.row z).val))

def bundleCap (s p n m : ℕ) : ℕ := 2 * (s + 1) ^ 2 + 1 + rowsCap n (rowCap p m)

theorem bundle_length (a : A.rules.Bundle) :
    (bundleWord q A a).length ≤ bundleCap (Fintype.card X) p A.n A.size := by
  rw [bundleWord, First.Labels.pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (permutation_size _)) _)
    (rowWords_length (fun z => corner_length q A z _))

variable [DecidableEq G]

abbrev bundleModel : Lift.Model where
  v := Lifts.view q.u q.faithful
  E := A.rules.Bundle
  down := Leaves.Bundle.down A.rules
  tag := bundleWord q A
  cap := bundleCap (Fintype.card X) p A.n A.size
  bound := bundle_length q A

def bundleAt (g : G) := (bundleModel q A).lift (q.gens.map (Leaves.Bundle.chosen A.rules)) g

theorem bundleAt_label (g : G) : (bundleAt q A g).g = g := by
  let M := bundleModel q A
  have he : M.project (q.gens.map (Leaves.Bundle.chosen A.rules)) = q.gens := by
    rw [Lift.Model.project, List.map_map]
    exact List.map_id _
  have h : g ∈ listGroup q.gens := q.top.symm ▸ Subgroup.mem_top g
  exact M.lift_eq _ _ (by rw [he]; exact h)

def recover : Demand q.P q.R q.x.val q.y.val d :=
  A.resection (fun z g => (bundleAt q A g).row z) fun z g => by
    have h := (bundleAt q A g).pass z
    rw [bundleAt_label] at h
    exact h

end

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
