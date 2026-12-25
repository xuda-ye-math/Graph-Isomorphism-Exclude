module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Outer
public import GIReduce.Bound.Ordinary.Elementary.Provenance
public import GIReduce.Bound.Ordinary.Elementary.SelectedCost
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Chain
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.ReachedAdapter

@[expose] public section

/-!
# Uniform slot cost on the actual final chain

Use the original elementary cover as permutation source. Only the
explicit classification hypothesis and a positive initial dimension
are needed to charge all perfect slots of the computed packing.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Vector GI.Vector.Source GI.Simple GI.Selection
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a R c : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)
    {B : C.child.Packing C.child.initial a R} (z : Affine.Frame.Selection B)

include x t C in
theorem child_index (hc : 1 ≤ c) (ho : OuterSections c) :
    ∏ i, minIndex (z.family.T i) ≤ j.degree ^ (2*c) := by
  have := C.child.dimension_pos_iff.mp C.positive
  have h := z.cost (child_origin x t C) j.base.domain.ρ.toPerm j.base.domain.faithful hc ho
  rwa [Nat.card_fin] at h

include x t C in
theorem child_weight (main : GI.CFSG.Factors)
    {w : z.family.I → ℕ} (hw : ∀ i, w i ≤ Source.width (z.family.T i)) :
    2 ^ omegaSum w ≤ j.degree ^ (2*GI.CFSG.Scale.outerPower*5) :=
  weight_power z.family.T hw (child_index x t C z GI.CFSG.Scale.outerPower_pos (.of_order main.outer_order))

variable (aut : ExceptionalAut.{0} d a) (hn : 0 < t.frame.dimension)

theorem last_selected :
    Nonempty (Affine.Frame.Selection (lastChain aut R x t hn).packed) :=
  t.frame.chain_selection aut R (x.request.task.top_input F t x.request.large).2.1 hn

theorem last_cost (main : GI.CFSG.Factors) :
    let L := lastChain aut R x t hn
    ∃ s : Affine.Frame.Selection L.packed,
      Fintype.card s.family.I + s.abelian = L.packed.slots ∧
      (∏ i, minIndex (s.family.T i)) ≤ j.degree ^ (2*GI.CFSG.Scale.outerPower) ∧
      2 ^ omegaSum (fun i => Source.width (s.family.T i)) ≤ j.degree ^ (2*GI.CFSG.Scale.outerPower*5) := by
  obtain ⟨s⟩ := last_selected (R := R) x t aut hn
  exact ⟨s,s.accounting,child_index x t _ s GI.CFSG.Scale.outerPower_pos (.of_order main.outer_order),
    child_weight x t _ s main (fun _ => le_rfl)⟩

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
