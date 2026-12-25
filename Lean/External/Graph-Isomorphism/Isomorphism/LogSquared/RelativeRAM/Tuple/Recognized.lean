module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Classify

@[expose] public section

/-! # The refinement is tied to the first successful answer of the scan -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay MatchPlay Star.Residual

variable {T : Type} [Group T] [DecidableEq T] {n d B E r : ℕ}
    (D : Star.Listing T) (τ : RightAction T (Fin n)) (i : Fin n)

def Chosen (C : Star.Refinement τ i B E) (r : ℕ) : Prop :=
  ∃ z : Models.Answer (Star.distinct D).elements.length,
    Models.scan (Star.distinct D).elements = some z ∧
    ∀ (k : ℕ) (f : T →* Perm k) (inj : Function.Injective f),
      Report (listed D f inj) τ i C r (Format.ofTrial z.1) z.1.val.m
        (z.1.val.p^(z.1.val.a/2)) z.2

theorem verified_choice (x : Star.Found D)
    (eq : Models.scan (Star.distinct D).elements = some x.val)
    (hd : EmbedsSym d T) (hw : d^32 ≤ B) (hn : B < n) (hr : 40008 ≤ r) (he : n^r ≤ E) :
    Chosen D τ i (verified D τ i x hd hw hn hr he) r := by
  refine ⟨x.val,eq,?_⟩
  intro k f inj
  let b := Format.ofTrial x.val.1
  have h : Nat.card b.K = x.val.1.val.p ^ x.val.1.val.a := by
    rw [← b.table.length]
    exact b.size_eq
  exact classified (listed D f inj) τ i b x.val.2 x.val.1.fits h x.property.1
    x.property.2.1 x.property.2.2 hd hw hn hr he

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem dispatched (main : CFSG) (ha : ¬ Simple.NaturalAlternating T) (hd : EmbedsSym d T)
    (hc : d^orderPower ≤ B) (ht : τ.Transitive) (hn : B < n)
    (more : E < Nat.card T → Star.Found D → Star.Refinement τ i B E) (big : E < Nat.card T)
    (w : ∀ x : Star.Found D, Models.scan (Star.distinct D).elements = some x.val →
      Chosen D τ i (more big x) r) :
    Chosen D τ i (Star.dispatch D τ i main ha hd hc ht hn more) r := by
  unfold Star.dispatch
  rw [dite_eq_right (show ¬ (Star.distinct D).elements.length ≤ E from
    fun e => big.not_ge ((Star.distinct_size D).ge.trans e))]
  exact w _ (found D τ i main ha hd hc ht hn)

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
