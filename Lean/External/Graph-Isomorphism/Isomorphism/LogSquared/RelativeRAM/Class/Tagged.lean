module

public import Isomorphism.LogSquared.ClassRAM.Order
public import Isomorphism.LogSquared.RelativeRAM.Coset.Schedule

@[expose] public section

/-! # The class marker and the terminal membership test on a tagged image -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeClassPlay
open GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.LogSquared.Wide.Wire.RelativeFactorPlay GI.LogSquared.Wide.Wire.RelativeRun
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead

open RelativeCosetPlay
variable {t : α → Tag}
abbrev cap (t : Tag) := Wide.width t.x.X.d t.x.X.w
abbrev cheapOrder (t : Tag) := Nat.card t.part ≤ t.E
abbrev pick (t : Tag) := Star.ShortBase.marker t.localGroup (cap t)
abbrev Adapted (t : Tag) := Shape t.localGroup t.S.refinement

theorem inject (t : Tag) : Function.Injective (embed t) := by
  intro a b e
  exact Subtype.ext (Subtype.ext e)

theorem order_bit (s : Screen Γ t) (e : Num Γ (fun i => (t i).E)) :
    Num Γ (fun i => bit (cheapOrder (t i))) :=
  within_test (T := fun i => (t i).part) (f := fun i => embed (t i)) s.size
    (fun i => inject (t i)) (fun i => (t i).localGroup) s.sublist e

theorem chosen (s : Screen Γ t) (b : Num Γ (fun i => cap (t i)))
    (u : ∀ i, Adapted (t i)) : Scan.Table Γ (fun i => embed (t i) (pick (t i))) :=
  first_marker (T := fun i => (t i).part) (f := fun i => embed (t i)) s.size
    (fun i => inject (t i)) (fun i => (t i).localGroup) s.sublist b (fun i => (u i).short)

theorem bottom (s : Screen Γ t) (u : ∀ i, Adapted (t i)) :
    Readable Γ (fun i => leaf (t i)) := by
  refine ⟨s.size,s.sublist,?_⟩
  intro β Δ e inc g hg
  apply (QuarticProjection.identity (G := fun i => (t (e i)).part)
    (fun i => embed (t (e i))) (fun i => inject (t (e i))) (s.size.weaken inc)
    (g := g) hg).congr
  intro i
  change bit (g i = 1) = bit (g i ∈ (t (e i)).S.refinement.last.group)
  rw [(u (e i)).leaf,Subgroup.mem_bot]

end GI.LogSquared.Wide.Wire.RelativeClassPlay
end
