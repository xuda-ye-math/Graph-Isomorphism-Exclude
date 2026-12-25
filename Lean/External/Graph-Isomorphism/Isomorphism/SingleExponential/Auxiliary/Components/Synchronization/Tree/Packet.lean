module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Bundle
public import GIMachine.Quartic.Elimination.Size

@[expose] public section

/-!
# One bounded record for a changing demand

The occurrence deck supplies the action and the center map. The record
stores only the current algebras, identity transfers and one bundle of
corrections per input generator. Both bounds use the same corner
dimension at every level.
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

section Encoding
variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] [Finite W] {d : Hand}
    (q : Comparison p G X W) (A : Demand q.P q.R q.x.val q.y.val d)

abbrev subrows (j : A.Index) := standardBasis (q.localBasis d (A.c j)).2
  (A.rules.K j).toSubmodule

def leafWord (j : A.Index) : Bits :=
  Codec.nat.put (subrows q A j).1 ++
    First.Labels.pair
      (columns (subrows q A j).2 (q.localBasis d (A.c j)).2 (A.rules.K j).toSubmodule.subtype)
      (vector (q.localBasis d (A.c j)).2 (A.rules.V j).val)

def leafCap (p m : ℕ) : ℕ := m + 1 + (2 * Elimination.capacity p m m + 1 + rowCap p m)

theorem leafWord_length (j : A.Index) :
    (leafWord q A j).length ≤ leafCap p A.size := by
  have rank : (subrows q A j).1 ≤ A.size := by
    have h := (A.rules.K j).toSubmodule.finrank_le
    rw [finrank_eq_card_basis (subrows q A j).2, Fintype.card_fin, A.common j] at h
    exact h
  have mat : (columns (subrows q A j).2 (q.localBasis d (A.c j)).2
      (A.rules.K j).toSubmodule.subtype).length ≤ Elimination.capacity p A.size A.size := by
    apply (Elimination.rows_length _ _).trans
    simp only [axes, Coordinates.fromBasis, List.length_map, List.length_finRange,
      corner_width q A j, Elimination.capacity]
    exact Nat.add_le_add (Nat.add_le_add_right rank _) (Nat.mul_le_mul_right _ rank)
  rw [leafWord, List.length_append, Codec.nat_length, First.Labels.pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right rank _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 mat) _) (corner_length q A j _))

variable [DecidableEq G]

def seedWords : Bits :=
  (bundleModel q A).tags (q.gens.map (Leaves.Bundle.chosen A.rules))

def record : Bits := First.Labels.pair (rowWords (leafWord q A)) (seedWords q A)

def recordCap (s p n m k : ℕ) : ℕ :=
  2 * rowsCap n (leafCap p m) + 1 + rowsCap k (bundleCap s p n m)

theorem record_length {n : ℕ} (hn : A.n ≤ n) :
    (record q A).length ≤ recordCap (Fintype.card X) p n A.size q.gens.length := by
  have ha := rowWords_length (leafWord_length q A)
  have hb := (bundleModel q A).tags_bound (q.gens.map (Leaves.Bundle.chosen A.rules))
  rw [List.length_map] at hb
  rw [record, First.Labels.pair_length]
  have mono (m : ℕ) : rowsCap A.n m ≤ rowsCap n m := Nat.mul_le_mul_right _ hn
  have cap : (bundleModel q A).cap ≤ bundleCap (Fintype.card X) p n A.size :=
    Nat.add_le_add_left (mono _) _
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (ha.trans (mono _))) _)
    (hb.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)))

end Encoding

section Bounds
variable {α : Type} {Γ : Context α} {s p n m k : α → ℕ}

theorem rowCap_num (hp : Num Γ p) (hm : Num Γ m) :
    Num Γ (fun i => rowCap (p i) (m i)) :=
  (hm.add (Num.const Γ 1)).add (hm.mul hp)

theorem recordCap_num (hs : Num Γ s) (hp : Num Γ p) (hn : Num Γ n) (hm : Num Γ m)
    (hk : Num Γ k) : Num Γ (fun i => recordCap (s i) (p i) (n i) (m i) (k i)) := by
  let one := Num.const Γ 1
  let two := Num.const Γ 2
  have hrow := rowCap_num hp hm
  have hleaf := (hm.add one).add (((two.mul (Elimination.capacity_num hp hm hm)).add one).add hrow)
  have htag := ((two.mul (Locate.power (hs.add one) 2)).add one).add (rowsCap_num hn hrow)
  exact ((two.mul (rowsCap_num hn hleaf)).add one).add (rowsCap_num hk htag)

end Bounds

section RAM
variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

theorem leafWord_shown (j : ∀ i, (A i).Index) (h : AtLeaf Γ q d A j) :
    Word Γ (fun i => leafWord (q i) (A i) (j i)) :=
  h.kernel.source.size.put.append (First.Labels.writePair h.kernel.images h.transfer)

theorem leafWord_read (h : Known Γ q)
    (j : ∀ i, (A i).Index)
    (hc : Word Γ (fun i => vector (q i).ambient.2 ((A i).c (j i)).val.val))
    (hw : Word Γ (fun i => leafWord (q i) (A i) (j i))) :
    AtLeaf Γ q d A j := by
  have t := First.Labels.readNat hw
  have r := First.Labels.readPair t.2
  have ring := (h.toView.localCorner d _ hc).algebra
  exact ⟨hc, ⟨⟨ring.prime, t.1⟩, ⟨ring.prime, ring.size⟩, r.1⟩, r.2⟩

theorem skeleton (h : Listed Γ q d A) : Skeleton Γ q d A :=
  ⟨h.known, h.action, h.leaf⟩

variable [∀ i, DecidableEq (G i)]

omit [∀ i, DecidableEq (G i)] in
theorem seedAtWord (h : Listed Γ q d A)
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => bundleWord (q i) (A i) (Leaves.Bundle.chosen (A i).rules (g i))) := by
  refine (skeleton h).write (a := fun i => Leaves.Bundle.chosen (A i).rules (g i)) hg ?_
  let n := fun i => (A i).n
  exact (h.liftFin n).source Sigma.snd (Num.finIndex Γ n) (fun z => g z.1) (hg.liftFin n)

theorem seedWords_shown (h : Listed Γ q d A) :
    Word Γ (fun i => seedWords (q i) (A i)) := by
  let n := fun i => (q i).gens.length
  have hg := h.known.labels
  have hn : Num Γ n := hg.count.congr (fun _ => List.length_map _)
  refine Lift.tags_map (M := fun i => bundleModel (q i) (A i))
    (fun i => (q i).gens) (fun i => Leaves.Bundle.chosen (A i).rules) hn ?_
  exact seedAtWord (h.liftFin n) (fun z => (q z.1).gens.get z.2)
    (Atom.Probe.entries (l := fun i => (q i).gens) (f := fun i => (q i).u) hg h.known.degree)

theorem record_shown (h : Listed Γ q d A) :
    Word Γ (fun i => record (q i) (A i)) := by
  let n := fun i => (A i).n
  have hl := (h.liftFin n).atRow Sigma.snd (Num.finIndex Γ n)
  exact First.Labels.writePair (Fields.tabulate h.action.count (leafWord_shown _ hl))
    (seedWords_shown h)

end RAM
end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
