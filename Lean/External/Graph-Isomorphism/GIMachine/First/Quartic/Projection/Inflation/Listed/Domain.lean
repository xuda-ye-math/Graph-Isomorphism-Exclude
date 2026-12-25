module

public import GIMachine.First.Quartic.Projection.Inflation.Plan.Width
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Slice
public import GIMachine.First.Cap.Log
public import GIReduce.Bound.Layers.Dimensions

@[expose] public section

/-!
# Computing the degree of the marked action

The extra domain consists of one copy of the kernel at each slot.
The exact width of the layer is obtained by the capped traversal on
the two visible generator lists.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked

open GI.Faithful Formula First First.Image
open GI.RAM.First.Quartic.Inflation.Plan

variable {d : ℕ} (t : TopQuestion d) (B U : Layer.Slice t.J) (hu : B.group ≤ U.group)

abbrev points := Layer.Pair t.points ⊕ (Layer.Points (B.passage U hu) t.q × Unit)

abbrev finite : Fintype (points t B U hu) :=
  letI := B.eqKernel U hu
  letI := Fintype.ofList (B.listing U hu).points (B.listing U hu).full
  inferInstance

abbrev equality : DecidableEq (points t B U hu) :=
  letI := B.eqKernel U hu
  inferInstance

theorem card :
    @Fintype.card (points t B U hu) (finite t B U hu) =
      t.points + t.points + t.q * B.width U := by
  let := finite t B U hu
  rw [← Nat.card_eq_fintype_card]
  simp only [points,Layer.Pair,Layer.Points,Nat.card_sum,Nat.card_fin,Nat.card_prod,
    (show Nat.card Unit = 1 by simp),Nat.mul_one,B.order U hu]

section Formula

variable {α : Type} {Γ : Context α} {d N : α → ℕ} (t : ∀ a, TopQuestion (d a))
    (B U : ∀ a, Layer.Slice (t a).J) (hu : ∀ a, (B a).group ≤ (U a).group)

theorem allowance (hc : Num Γ (fun a => projectedCap (d a) (N a))) (hn : Num Γ N) :
    Num Γ (fun a => Layer.allowance (d a) (N a)) := by
  apply (hc.mul (Cap.fixed_power hn 25)).congr
  intro a
  rw [Layer.allowance,projectedCap,projectedCap,Nat.mul_assoc,← Nat.pow_succ']

theorem card_num (hn : Num Γ (fun a => (t a).points)) (hq : Num Γ (fun a => (t a).q))
    (hs : Num Γ (fun a => (t a).J.degree)) (hb : Given Γ B) (ht : Given Γ U)
    (hc : Num Γ (fun a => Layer.allowance (d a) (N a)))
    (hw : ∀ a, (B a).width (U a) ≤ Layer.allowance (d a) (N a)) :
    Num Γ (fun a => @Fintype.card (points (t a) (B a) (U a) (hu a))
      (finite (t a) (B a) (U a) (hu a))) :=
  ((hn.add hn).add (hq.mul (width_num hs hb ht hu hc hw))).congr
    (fun a => (card (t a) (B a) (U a) (hu a)).symm)

end Formula

end GI.RAM.QuarticProjection.Inflation.Marked
