module

public import GIMachine.First.Quartic.Projection.Listed.Anchor.Coordinates
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Observation

@[expose] public section

/-!
# Numbered comparison of quotient anchors

The comparison uses the outer inverse image and a single membership
test in the list of denominator generators. It does not enumerate the
local quotient or depend on its order.
-/

namespace GI.RAM.QuarticProjection.Listed.Anchor

open GI.Faithful GI.Position.Batches
open Formula First First.Image First.Affine.Chart

variable {α : Type} {Γ : Context α} {Y : α → Type}
    {d : α → ℕ} (J : ∀ a, TopBase (d a)) (q : α → ℕ)
    (R : ∀ a, Domain (Wreath.map (Fin (q a)) (J a).cover.project) (Y a))
    (i : ∀ a, Fin (q a))
    (hq : Num Γ q) (hs : Num Γ (fun a => (J a).degree))
    (hi : Num Γ (fun a => (i a).val))
    (hl : PermList Γ (fun a => (J a).cover.relations.map (J a).cover.group.subtype))

theorem equal {x y : α → ℕ} (hx : Num Γ x) (hy : Num Γ y) :
    Num Γ (fun a => bit (x a = y a)) := by
  apply (hx.iteEq hy (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

include hq hs hi hl in
theorem «matches» : Seed.Matches Γ (fun a => (R a).action)
    (fun a => (R a).anchor (i a)) (fun a => Wreath.numbered (q a) (J a).cover.group.subtype) := by
  intro β Δ e r he g h hg hh
  let B := fun b => localNumber (J (e b))
  let x := fun b => i (e b)
  have bp := hq.pull e r he (Δ := Δ)
  have bs := hs.pull e r he (Δ := Δ)
  have bx := hi.pull e r he (Δ := Δ)
  have rel : PermList Δ (fun b => (J (e b)).cover.relations.map
      (J (e b)).cover.group.subtype) := Word.pull hl e r he
  have p := equal (inverse_slot B g x bp bs bx hg) (inverse_slot B h x bp bs bx hh)
  have u := local_table B g x bp bs bx hg
  have v := local_table B h x bp bs bx hh
  have z := rel.member (u.mul (v.inv bs) bs) bs
  apply (bit_and p z).congr
  intro b
  exact congrArg bit (propext (recorded (J (e b)) (R (e b)) (x b) (g b) (h b)).symm)

end GI.RAM.QuarticProjection.Listed.Anchor
