module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Inspect
public import Isomorphism.SingleExponential.Auxiliary.Refinement.Choose

@[expose] public section

/-!
# A physical solver shared by the first and higher comparisons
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

theorem inspect : Emits f Γ w t r a s (fun i => (a i).inspect (s i) (d i) S hc E) := by
  let A i := (a i).rightFails (s i)
  let B i := (a i).leftFails (s i)
  apply Emits.branch A (run.rightProjection h.base).bad
  · let g := @Subtype.val α A
    let u (i : Subtype A) := i.property.choose
    have rows := (run.reindex g).rightRows (h.reindex g).base u (fun i => i.property.choose_spec)
    exact Emits.finish (run.reindex g) _
      (fun i => (a (g i)).exitRight _ _ _ _ _ i.property)
      ((h.reindex g).obstruction (fun i => (s (g i)).rightCut (u i)) rows)
  let g := @Subtype.val α (fun i => ¬ A i)
  apply Emits.branch (B ∘ g) ((run.leftProjection h.base).bad.reindex g)
  · let j := g ∘ (@Subtype.val _ (B ∘ g))
    let u (i : Subtype (B ∘ g)) := i.property.choose
    have rows := (run.reindex j).leftRows (h.reindex j).base u (fun i => i.property.choose_spec)
    exact Emits.finish (run.reindex j) _
      (fun i => (a (j i)).exitLeft _ _ _ _ _ i.val.property i.property)
      ((h.reindex j).obstruction (fun i => (s (j i)).leftCut (u i)) rows)
  · let j := g ∘ (@Subtype.val _ fun i => ¬ B (g i))
    have cmp := (h.reindex j).compare (run.reindex j) S hc he
      (fun i => (a (j i)).rightClear _ i.val.property)
      (fun i => (a (j i)).leftClear _ i.property)
    exact cmp.congr fun i => ((a (j i)).ready _ _ _ _ _ i.val.property i.property).symm

theorem solve : Report f Γ w t r (fun i => (a i).solve (s i) (d i) S hc E) := by
  let v i := (a i).driver (d i) S hc E
  have u := RefinementRAM.iterate v h.base run (fun j _ cur => ((h.weaken j).inspect cur S hc he).step)
  exact (h.inspect u S hc he).final _ (fun i => (v i).final (s i))

end AtArena
end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
