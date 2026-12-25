module

public import GIMachine.First.Quartic.Projection.Wide.Model
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Matches
public import Isomorphism.First.Quartic.Projection.Wide.Commute

@[expose] public section

/-!
# Reading the action on an affine anchor

The product of the two given elements, with the second inverted,
stabilizes an anchor exactly when the two images agree. Extract its
two local permutations from the two numbered source blocks.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First First.Image

variable {α : Type} {Γ : Context α} {d j : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {i : ∀ a, Fin (t a).q}

theorem read_anchor (hj : ∀ a, 0 < j a)
    (hq : Num Γ (fun a => (t a).q)) (hs : Num Γ (fun a => (t a).J.degree))
    (hi : Num Γ (fun a => (i a).val))
    (hl : PermList Γ (fun a => (t a).J.cyclicLifts.map (t a).J.cover.group.subtype))
    (hr : PermList Γ (fun a => ((t a).J.relations (j a)).map (t a).J.cover.group.subtype))
    (g h : ∀ a, (t a).matching)
    (hg : Scan.Table Γ (fun a => action (t a) (g a)))
    (hh : Scan.Table Γ (fun a => action (t a) (h a))) :
    Num Γ (fun a => bit (
      let R := (t a).affineDomain (j a) (hj a)
      R.action.act (R.anchor (i a)) (g a) = R.action.act (R.anchor (i a)) (h a))) := by
  let n := fun a => (t a).points
  have hn : Num Γ n := hq.add (hq.mul hs)
  let z := fun a => g a * (h a)⁻¹
  have hz : Scan.Table Γ (fun a => action (t a) (z a)) := by
    apply Word.congr (hg.mul (hh.inv (hn.add hn)) (hn.add hn))
    intro a
    simp only [z,map_mul,map_inv]
  obtain ⟨u,v⟩ := Cyclic.blocks (u := fun a => (t a).faithful) (fun a => (z a).val) hn hz
  let B := fun a => Listed.Anchor.localNumber (t a).J
  have x := Listed.Anchor.local_table B (fun a => (z a).val.1) i hq hs hi u
  have y := Listed.Anchor.local_table B (fun a => (z a).val.2) i hq hs hi v
  let o := fun a => Listed.Spread.outer_model (t a)
  have ho : Num Γ (fun a => ((z a).val.1.outer (i a)).val) :=
    (u.apply (j := fun a => Fin.castLE (o a).le (i a)) hi).congr
      (fun a => (o a).apply (z a).val.1 (i a))
  have localBit := local_test (d := d) (j := j) (J := fun a => (t a).J)
    (fun a => (z a).val.1.base (i a)) (fun a => (z a).val.2.base (i a)) hs hl hr x y
  apply (bit_and (Listed.Anchor.equal ho hi) localBit).congr
  intro a
  apply congrArg bit
  apply propext
  rw [Fin.val_inj]
  exact (anchor_iff (j a) (t a) (hj a) (i a) (g a) (h a)).symm

end GI.RAM.QuarticProjection.Wide
