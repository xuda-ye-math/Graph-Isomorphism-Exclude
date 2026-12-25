module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Wire
public import GIMachine.First.Affine.Chart.Locate.Order

@[expose] public section

/-!
# Observable operations on a group of simultaneous source lifts

It suffices to know the occurrence action and the corner of each row.
In particular no section at an arbitrary label is used to multiply
or invert two bundles.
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

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

structure Skeleton (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (d : Hand) (A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d) : Prop where
  known : Known Γ q
  action : CoverRAM.Action Γ (fun i => (q i).u) (fun i => (A i).action)
  leaf : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (A (e i)).Index, Num Δ (fun i => (j i).val) →
      AtLeaf Δ (fun i => q (e i)) d (fun i => A (e i)) j

namespace Skeleton

variable (h : Skeleton Γ q d A)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Skeleton Δ (fun i => q (e i)) d (fun i => A (e i)) where
  known := h.known.weaken f
  action := h.action.weaken f
  leaf t := h.leaf (e := e ∘ _) ⟨t.port ∘ f.port,fun j i =>
    (t.value (f.port j) i).trans (f.value j _)⟩

theorem liftFin (n : α → ℕ) :
    Skeleton (Γ.bindFin n) (fun i => q i.1) d (fun i => A i.1) :=
  h.weaken ⟨some,fun _ _ => rfl⟩

theorem atRow (j : ∀ i, (A i).Index) (hj : Num Γ (fun i => (j i).val)) : AtLeaf Γ q d A j :=
  h.leaf (e := id) ⟨id,fun _ _ => rfl⟩ j hj

theorem size : Num Γ (fun i => (A i).size) := by
  let j := fun i => (A i).first
  have z := h.atRow j (Num.const Γ 0)
  exact (h.known.toView.localCorner d _ z.center).algebra.size.congr
    fun i => corner_width (q i) (A i) (j i)

theorem capacity : Num Γ (fun i => bundleCap (Fintype.card (X i)) (p i) (A i).n (A i).size) :=
  let one := Num.const Γ 1
  let rc := (h.size.add one).add (h.size.mul h.known.algebra.prime)
  (((Num.const Γ 2).mul (Locate.power (h.known.degree.add one) 2)).add one).add
    (rowsCap_num h.action.count rc)

omit h in
theorem readLabel {a : ∀ i, (A i).rules.Bundle}
    (ha : Word Γ (fun i => bundleWord (q i) (A i) (a i))) :
    Scan.Table Γ (fun i => (q i).u (a i).g) := (First.Labels.readPair ha).1

omit h in
theorem readRow {a : ∀ i, (A i).rules.Bundle}
    (ha : Word Γ (fun i => bundleWord (q i) (A i) (a i)))
    (j : ∀ i, (A i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector ((q i).localBasis d ((A i).c (j i))).2 ((a i).row (j i)).val) :=
  unpackRow (First.Labels.readPair ha).2 j hj

theorem write {a : ∀ i, (A i).rules.Bundle} (hg : Scan.Table Γ (fun i => (q i).u (a i).g))
    (hr : Word (Γ.bindFin fun i => (A i).n) (fun z =>
      vector ((q z.1).localBasis d ((A z.1).c z.2)).2 ((a z.1).row z.2).val)) :
    Word Γ (fun i => bundleWord (q i) (A i) (a i)) :=
  First.Labels.writePair hg (Fields.tabulate h.action.count hr)

theorem one :
    Word Γ (fun i => bundleWord (q i) (A i) 1) := by
  apply h.write
  · exact Word.congr (Scan.Table.identity h.known.degree) fun i => (congrArg
      (Codec.permutation _).put ((q i).u.map_one)).symm
  let n := fun i => (A i).n
  have t := h.liftFin n
  exact t.known.identity d (t.atRow Sigma.snd (Num.finIndex Γ n)).center

theorem multiplyRow (a b : ∀ i, (A i).rules.Bundle)
    (ha : Word Γ (fun i => bundleWord (q i) (A i) (a i)))
    (hb : Word Γ (fun i => bundleWord (q i) (A i) (b i)))
    (j : ∀ i, (A i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector ((q i).localBasis d ((A i).c (j i))).2
      (((a i) * (b i)).row (j i)).val) := by
  let g := fun i => (a i).g
  let k := fun i => (b i).g
  have hg := readLabel ha
  have hk := readLabel hb
  let j' := fun i => (A i).action.act (j i) (g i)
  have hj' := h.action.act j hj g hg
  have l := h.atRow j hj
  have l' := h.atRow j' hj'
  have ring := (h.known.toView.localCorner d _ l.center).algebra
  have p := h.known.pull d l.center l'.center g hg (fun i => (A i).rules.step (j i) (g i))
  have t := h.known.twist d l.center g k hg hk
    (fun i => (A i).rules.step (j i) (g i)) (fun i => (A i).rules.step (j' i) (k i))
  exact ring.mul _ _ (ring.mul _ _ (readRow ha j hj) (p.apply _ (readRow hb j' hj'))) t

theorem multiply (a b : ∀ i, (A i).rules.Bundle)
    (ha : Word Γ (fun i => bundleWord (q i) (A i) (a i)))
    (hb : Word Γ (fun i => bundleWord (q i) (A i) (b i))) :
    Word Γ (fun i => bundleWord (q i) (A i) (a i * b i)) := by
  apply h.write
  · exact Word.congr ((readLabel ha).mul (readLabel hb) h.known.degree)
      fun i => (congrArg (Codec.permutation _).put ((q i).u.map_mul (a i).g (b i).g)).symm
  let n := fun i => (A i).n
  exact (h.liftFin n).multiplyRow (fun z => a z.1) (fun z => b z.1)
    (ha.liftFin n) (hb.liftFin n) Sigma.snd (Num.finIndex Γ n)

theorem inverseLabel (a : ∀ i, (A i).rules.Bundle)
    (ha : Word Γ (fun i => bundleWord (q i) (A i) (a i))) :
    Scan.Table Γ (fun i => (q i).u ((a i)⁻¹).g) :=
  Word.congr ((readLabel ha).inv h.known.degree) fun i => by
    dsimp only
    rw [Leaves.Bundle.inverse_label, map_inv]

theorem inverseRow (a : ∀ i, (A i).rules.Bundle)
    (ha : Word Γ (fun i => bundleWord (q i) (A i) (a i)))
    (j : ∀ i, (A i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector ((q i).localBasis d ((A i).c (j i))).2
      (((a i)⁻¹).row (j i)).val) := by
  let g := fun i => ((a i)⁻¹).g
  let k := fun i => (a i).g
  have hg := h.inverseLabel a ha
  have hk := readLabel ha
  let j' := fun i => (A i).action.act (j i) (g i)
  have hj' := h.action.act j hj g hg
  have l := h.atRow j hj
  have l' := h.atRow j' hj'
  have ring := (h.known.toView.localCorner d _ l.center).algebra
  have p := h.known.pull d l.center l'.center g hg (fun i => (A i).rules.step (j i) (g i))
  have t := h.known.twist d l.center g k hg hk
    (fun i => (A i).rules.step (j i) (g i)) (fun i => (A i).rules.step (j' i) (k i))
  have e := h.known.identity d l.center
  have left := ring.mul _ _ e (BasisRAM.inverse ring _ t)
  have right := BasisRAM.inverse ring
    (fun i => ((q i).side d).motion.send ((A i).rules.step (j i) (g i)) ((a i).row (j' i)))
    (p.apply _ (readRow ha j' hj'))
  simp only [Leaves.Bundle.inverse_row, Units.val_mul]
  exact ring.mul _ _ left right

theorem invert (a : ∀ i, (A i).rules.Bundle)
    (ha : Word Γ (fun i => bundleWord (q i) (A i) (a i))) :
    Word Γ (fun i => bundleWord (q i) (A i) (a i)⁻¹) := by
  apply h.write (h.inverseLabel a ha)
  let n := fun i => (A i).n
  exact (h.liftFin n).inverseRow (fun z => a z.1) (ha.liftFin n) Sigma.snd (Num.finIndex Γ n)

theorem operations [∀ i, DecidableEq (G i)] :
    Lift.Operations Γ (fun i => bundleModel (q i) (A i)) where
  degree := h.known.degree
  capacity := h.capacity
  one := h.one
  multiply f := (h.weaken f).multiply
  invert f := (h.weaken f).invert

end Skeleton
end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
