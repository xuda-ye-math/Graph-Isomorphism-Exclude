module

public import Isomorphism.LogSquared.LightRAM.Operators
public import Isomorphism.First.Enumeration.Mixed.Selection.Seed

@[expose] public section

/-! # Select in the original position group using retained unit labels -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead


structure Source (j : Job) where
  domain : Subset.Domain j.A.W.Z
  generators : List j.A.W.H
  full : listGroup generators = ⊤
  sizes : Sizes j.A.W.s.d j.A.W.H
  picks : ∀ I b, (GI.Selection.build j.A.W.ρ generators full domain j.A.W.hd sizes).choose I b =
    j.A.W.A.choose I b
  size : j.A.W.D ≤ j.B.s

namespace Source

variable {j : Job} (d : Source j)

abbrev original : Board where
  X := j.A.W.Z
  d := d.domain

abbrev perm := d.original.rank.permCongrHom.toMonoidHom.comp j.A.W.ρ.toPerm

abbrev query (h : j.tracked) : Selector.Query where
  B := d.original
  C := board j.x
  P := j.B.P
  m := j.B.b
  v := j.B.v
  anchor := j.A.anchor
  key := j.N.R.domain.anchor
  width := j.A.width
  localWidth := j.N.width j.A.W.e
  inherited y := ⟨j.z.T.keep y,h.1 y,h.2 y⟩
  G := j.A.W.H
  ρ := j.A.W.ρ
  gens := d.generators
  generated := d.full
  d := j.A.W.s.d
  hd := j.A.W.hd
  sizes := d.sizes

theorem seed (h : j.tracked) :
    (d.query h).seed = Local.Policy.seed j.B.policy j.N := by
  rw [j.policy]
  unfold Selector.Query.seed
  have he : (d.query h).world.output = j.A.picked j.N :=
    d.picks (j.A.marked j.N (j.A.active j.N)) (j.A.goal j.N)
  rw [he]
  rfl

include d in
theorem good (h : j.tracked) : j.x.Good := by
  refine ⟨j.z.size.trans d.size,?_⟩
  change Local.Policy.Valid j.B.policy j.N
  rw [j.policy]
  exact (show j.A.Good j.N from ⟨j.z.size,j.z.widths,j.z.T,h⟩)

def reframe (z : j.Stage) (f : j.Coordinates z) : Source (j.reframe z f) :=
  ⟨d.domain,d.generators,d.full,d.sizes,d.picks,d.size⟩

end Source

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
