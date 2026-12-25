module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Native
public import Isomorphism.LogSquared.RelativeRAM.Class.Installed

@[expose] public section

/-! # Supply the ladder from the actual search report, without an assumed shape -/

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

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay RelativePowerPlay RelativeCosetPlay
variable {t : α → Tag} {d : α → Presentation} {u : α → Format} {m : α → ℕ}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)} {b : ∀ i, Alphabet (d i)}

set_option exponentiation.threshold 40008 in
theorem shaped (z : Tag) (p : Presentation) (c : Alphabet p) (f : p.G →* (target z).G)
    (h : Matches (target z) (action z) z.S.point p c f 40008 z.S.refinement) :
    Shape (quest z p c f) z f :=
  ⟨h.leaf,h.path⟩

set_option exponentiation.threshold 40008 in
theorem identified (s : Site Γ t) (v : CoordinateTable Γ u m d r)
    (k : Known Γ d b)
    (h : ∀ i, Identified (target (t i)) (action (t i)) (t i).S.point
      (t i).S.refinement 40008 (d i) (b i)) :
    RelativeClassPlay.Access Γ t := by
  choose e he using h
  have w := mapped s v e k
  have l := fun i => shaped (t i) (d i) (b i) (e i).readout (he i)
  exact ⟨terminal s.screen w l,ladder s.screen w l⟩

theorem polarized {p : ∀ i, PolarData (u i) (m i)} (s : Site Γ t)
    (v : CoordinateTable Γ u m (fun i => (p i).group) (fun i => (p i).coords))
    (h : ∀ i, PolarReport (target (t i)) (action (t i)) (t i).S.point
      (t i).S.refinement 40008 (p i)) :
    RelativeClassPlay.Access Γ t :=
  identified s v (polar_known (p := p) v) h

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
