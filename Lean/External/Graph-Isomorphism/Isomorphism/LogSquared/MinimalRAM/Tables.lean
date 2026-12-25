module

public import Isomorphism.LogSquared.MinimalRAM.Correct

@[expose] public section

/-! # Table identities for a factor action and its lifts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Block

variable {G T : Type} [Group G] [Group T] {m : ℕ} (D : Block G T m)

theorem below {l : List G} (h : listGroup l ≤ D.H) :
    (l.map D.lift).map D.X.subtype = l.map D.act := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact (D.table (D.lift x)).symm.trans
    (congrArg D.act (D.from_lift (h (Subgroup.subset_closure hx))))

theorem tables : D.cover.generators.map D.cover.group.subtype = D.s.map D.act :=
  D.below le_rfl

theorem relations : D.cover.relations.map D.cover.group.subtype = D.r.map D.act :=
  D.below (D.kernel.trans_le D.saturated)

variable (f : G →* G) (h : D.Stable f)

theorem images : ((D.arrow f h).pairs.map Prod.snd).map D.cover.group.subtype =
    (D.s.map (D.use f)).map D.act := by
  change (((D.s.map D.lift).map (fun g => (g,D.move f g))).map Prod.snd).map
    D.X.subtype = _
  simp only [List.map_map]
  apply List.map_congr_left
  intro x hx
  change (D.move f (D.lift x)).val = D.act (D.use f x)
  rw [← D.table,D.unpack_move,D.from_lift (Subgroup.subset_closure hx)]

theorem entry (y : D.cover.group) : D.cover.group.subtype y = D.act (D.unpack y) :=
  (D.table y).symm

theorem result : D.cover.group.subtype (InnerRAM.representative (D.arrow f h)) =
    D.act (D.component f h) := D.entry (InnerRAM.representative (D.arrow f h))

end Block

end GI.LogSquared.MinimalRAM
end
