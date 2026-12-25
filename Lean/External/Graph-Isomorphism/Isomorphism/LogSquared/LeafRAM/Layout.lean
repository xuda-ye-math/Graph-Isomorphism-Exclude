module

public import Isomorphism.LogSquared.LeafRAM.Labels

@[expose] public section

/-! # All row dimensions and the generator action on labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

def layout (y : ChiefJob) :=
  header (positions y).length
    (Driver.frame ((Codec.permutation (positions y).length).list.put
      (y.N.gens.map (CoordinatePlay.action y).toPerm)) ++
      fields (List.ofFn fun i : Index y => Codec.nat.put (SampleChart.size y i)))

theorem layout_read {y : α → ChiefJob} (h : ChartData Γ y) :
    Word Γ (fun b => layout (y b)) := by
  have l := columns _ h
  let n := fun b => (positions (y b)).length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have widths := SampleChart.dimension (h.pull _ inc) Sigma.snd (Num.finIndex Γ n)
  have w := Fields.tabulate (n := n)
    (f := fun b i => Codec.nat.put (SampleChart.size (y b) i)) l.count widths.put
  exact l.count.put.append ((Fields.frame_word l.gens).append w)

theorem layout_measured (k : ℕ) :
    Executes (fun x : Leaf k => x.d) Leaf.body
      (fun x => layout (x.chart main c pol)) := by
  apply execute
  intro α Γ e h
  exact layout_read (read main c pol (x := e) h)

end GI.LogSquared.Wide.Wire.LeafPlay
end
