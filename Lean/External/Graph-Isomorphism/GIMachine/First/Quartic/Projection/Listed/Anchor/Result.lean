module

public import GIMachine.First.Quartic.Projection.Listed.Anchor.Matches
public import GIReduce.Bound.Cyclic.Rows

@[expose] public section

/-!
# Anchor comparisons for the original question and every power quotient
-/

namespace GI.RAM.QuarticProjection.Listed.Anchor

open GI.Faithful GI.Position.Batches
open Formula First First.Image First.Affine.Chart

variable {α : Type} {Γ : Context α} {d : α → ℕ} (t : ∀ a, TopQuestion (d a))

theorem listed (i : ∀ a, Fin (t a).q)
    (hq : Num Γ (fun a => (t a).q)) (hs : Num Γ (fun a => (t a).J.degree))
    (hi : Num Γ (fun a => (i a).val))
    (hl : PermList Γ (fun a => (t a).J.cover.relations.map (t a).J.cover.group.subtype)) :
    Seed.Matches Γ (fun a => (model (t a)).R.action) (fun a => (model (t a)).R.anchor (i a))
      (fun a => (model (t a)).u) :=
  Anchor.matches (fun a => (t a).J) (fun a => (t a).q)
    (Y := fun a => (t a).Space) (fun a => (t a).anchors) i hq hs hi hl

theorem level (j : α → ℕ) (i : ∀ a, Fin (t a).q)
    (hq : Num Γ (fun a => (t a).q)) (hs : Num Γ (fun a => (t a).J.degree))
    (hi : Num Γ (fun a => (i a).val))
    (hl : PermList Γ (fun a => ((t a).J.relations (j a)).map (t a).J.cover.group.subtype)) :
    Seed.Matches Γ (fun a => ((t a).domain (j a)).action)
      (fun a => ((t a).domain (j a)).anchor (i a)) (fun a => (t a).faithful) :=
  Anchor.matches (fun a => (t a).J.level (j a)) (fun a => (t a).q)
    (Y := fun a => (t a).LayerSpace (j a)) (fun a => (t a).domain (j a)) i hq hs hi hl

end GI.RAM.QuarticProjection.Listed.Anchor
