module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Entries
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Generator
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Radical
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Decks
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Rows

@[expose] public section

/-!
# Physical diagonal entries for radical comparisons

Use the incidence test for the zero padding. On an active entry,
compute its leaf coordinate, and apply the center transport into
the base corner. The target unit and its inverse are evaluated at
that leaf before applying the center transport.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

namespace IdealRAM

open GI.Auxiliary.SingleExponential.Operators

variable (h : Listed Γ q d A)
include h

theorem value (dest : Bool) (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val)) :
    Word Γ (fun i => vector ((q i).localBasis d ((A i).c (z i))).2
      (IdealRows.value (A i).rules ((q i).localBasis d) dest (z i))) := by
  let c := fun i => (A i).c (z i)
  have f := h.atRow z hz
  have a := (h.known.toView.localCorner d c f.center).algebra
  have u := radicalIdealSubbasis a f.kernel
  cases dest with
  | false => exact generator a u
  | true =>
    have e : Scan.Table Γ (fun i => (q i).u 1) := by
      apply Word.congr (Scan.Table.identity h.known.degree)
      intro i
      dsimp only
      rw [map_one]
    have g := h.known.pull d f.center f.center (fun _ => 1) e
      (fun i => ((q i).side d).labels.act_one (c i))
    apply g.back (fun i => (((q i).side d).motion.pull
      (((q i).side d).labels.act_one (c i))).injective)
    apply (conjugate a u (fun i => (A i).rules.V (z i)) f.transfer).congr
    intro i
    apply congrArg (vector _)
    let v := (A i).rules.V (z i)
    let t := IdealRows.turn (A i).rules (z i)
    let r := IdealRows.raw (A i).rules ((q i).localBasis d) (z i)
    let k := ((q i).side d).motion.pull (((q i).side d).labels.act_one (c i))
    change (v⁻¹).val * r * v.val = k (t.symm r)
    have he : v.val * k (t.symm r) * (v⁻¹).val = r := t.apply_symm_apply r
    exact (congrArg (fun x => (v⁻¹).val * x * v.val) he).symm.trans (by
      rw [← mul_assoc,Units.inv_mul_cancel_left,Units.inv_mul_cancel_right])

variable {D : ∀ i, Deck (G i)} (u : CoverRAM.Display Γ (fun i => (q i).u) D)
    (j : ∀ i, (D i).J ≤ centerStab (A i)) (zero : ∀ i, UnitBase (D i))

theorem base (zero : ∀ i, UnitBase (D i)) : Word Γ (fun i => vector (q i).ambient.2
    (deckCenter (A i) (D i) (deckBase (D i))).val.val) := by
  apply (h.atRow (fun i => (A i).first) (Num.const _ 0)).center.congr
  intro i
  have he : deckCenter (A i) (D i) (deckBase (D i)) = (A i).c (A i).first := by
    change ((q i).side d).labels.act ((A i).c (A i).first) ((D i).rep (deckBase (D i))) = _
    rw [zero i,RightAction.act_one]
  rw [he]

include u zero

theorem entry (dest : Bool) (r : ∀ i, G i) (hr : Scan.Table Γ (fun i => (q i).u (r i)))
    (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val)) :
    Word Γ (fun i => vector ((q i).localBasis d (deckCenter (A i) (D i) (deckBase (D i)))).2
      (IdealRows.entry (deckLevel (A i) (D i) (j i)) (deckBase (D i))
        (A i).rules ((q i).localBasis d) dest (r i) (z i))) := by
  let inside := fun i => z i ∈ (D i).subset (A i).action (A i).first (deckBase (D i))
  have f : Num Γ (fun i => bit (inside i)) :=
    h.action.incidence u (fun i => (A i).first) (Num.const _ 0)
      (fun i => deckBase (D i)) (Num.const _ 0) z hz
  have b := base h zero
  apply cases_word f
  · let e := @Subtype.val α inside
    have l := h.reindex e
    let y := fun i => (A (e i)).action.act (z (e i)) (r (e i))
    have t : Scan.Table (Γ.reindex e) (fun i => (q (e i)).u (r (e i))) := Word.reindex hr e
    have a := l.action.act (fun i => z (e i)) (hz.reindex e) (fun i => r (e i)) t
    have p := l.known.pull d (b.reindex e) (l.atRow y a).center (fun i => r (e i)) t
      (fun i => IdealRows.place (deckLevel (A (e i)) (D (e i)) (j (e i)))
        (deckBase (D (e i))) (r (e i)) (z (e i)) i.property)
    exact (p.apply _ (value l dest y a)).congr fun i =>
      congrArg (vector _) (IdealRows.entry_on _ _ _ _ _ _ _ i.property).symm
  let e := @Subtype.val α (fun i => ¬inside i)
  have w := (h.known.toView.localCorner d _ b).algebra.zero
  exact (w.reindex e).congr fun i =>
    congrArg (vector _) (IdealRows.entry_off _ _ _ _ _ _ _ i.property).symm

end IdealRAM

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
