module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Compare

@[expose] public section

/-!
# Selecting the branch from the displayed matrices
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

namespace Reduction

open RefinementRAM

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    {P : α → Prop} {a : ∀ i, Arena (t i) (r i) (P i)}
    {s : ∀ i, (a i).States}

namespace AtArena

variable (h : AtArena f Γ w d t r a) (run : Loaded Γ w s)
    (S : SmallTable.Solver) (hc : 2 ≤ c) {E : Engine c} (he : E.Renders)

include h run he

theorem compare (e : ∀ i, IsSemisimpleRing (s i).P.coeff)
    (b : ∀ i, IsSemisimpleRing (s i).R.coeff) :
    Emits f Γ w t r a s (fun i => (a i).compare (s i) (d i) S hc E (e i) (b i)) := by
  let q i := (a i).part (s i) (e i) (b i)
  have view := h.view run e b
  have data := Components.Part.presented q h.record.input.frame view
  apply Emits.branch (fun i => (q i).q.goal = Set.univ) data.universal
  · let g := @Subtype.val α (fun i => (q i).q.goal = Set.univ)
    exact Emits.finish (run.reindex g)
      (fun i => .pass ((a (g i)).full (s (g i)) (e (g i)) (b (g i)) i.property))
      (fun i => (a (g i)).yes _ _ _ _ _ _ _ i.property) (Report.pass (fun _ => ⟨_,rfl⟩))
  let g := @Subtype.val α (fun i => ¬ (q i).q.goal = Set.univ)
  apply Emits.branch (fun i => (q (g i)).q.individual) (data.reindex g).individual
  · let j := g ∘ (@Subtype.val _ fun i => (q (g i)).q.individual)
    have received := he (fun i => q (j i)) (fun i => (a (j i)).strict)
      (fun i => (a (j i)).rightSize (s (j i))) (fun i => (a (j i)).leftSize (s (j i)))
      (fun i => i.val.property) (fun i => i.property) (h.reindex j).record.input (view.reindex j)
    have u := (h.reindex j).interpret (run.reindex j) (fun i => e (j i)) (fun i => b (j i))
      _ received
    exact u.congr fun i => ((a (j i)).further _ _ S hc _ _ _ i.val.property i.property).symm
  · let j := g ∘ (@Subtype.val _ fun i => ¬ (q (g i)).q.individual)
    have u := (h.reindex j).record
    have bad := AtRecord.mismatch u (fun i => q (j i)) (fun i => (a (j i)).strict)
      S hc (view.reindex j) (fun i => i.property)
    exact Emits.finish (run.reindex j) _
      (fun i => (a (j i)).failed _ _ _ _ _ _ _ i.val.property i.property)
      (Report.task u.packet _ (fun _ => rfl) bad)

end AtArena
end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
