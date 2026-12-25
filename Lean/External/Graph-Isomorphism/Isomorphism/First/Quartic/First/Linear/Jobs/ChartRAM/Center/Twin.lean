module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.Site
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Paired

@[expose] public section

/-!
# The doubled chart of a selected site

The preimage used by the machine comes from the same computed
center list as the semantic handler. Membership in the paired group
can therefore be checked without numbering a denoted group.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Abelian.Preliminary.Centers

structure Twin where
  x : Setting
  selected : x.C.selected = true

namespace Twin

variable (t : Twin)

abbrev E := t.x.cut.toValid.selectedRows

instance normal (i : t.x.I) : (t.E i).Normal := by
  let _ : (t.E i).Characteristic :=
    t.x.cut.toValid.selectedRows_characteristic t.selected t.x.uniform i
  infer_instance

theorem accepted (i : t.x.I) : GI.Abelian.Heavy.Accept (t.E i) :=
  t.x.cut.toValid.selectedRows_accepted t.selected t.x.uniform i

abbrev Z := product t.x.π t.x.e (Direct.centers t.E)

instance centers_normal : t.Z.Normal := t.x.moves.centers t.accepted

instance rows_normal : (product t.x.π t.x.e t.E).Normal :=
  t.x.moves.accepted t.accepted

abbrev W := t.x.C.computed.centers t.x.C

theorem hw : listGroup t.W = t.Z.comap t.x.q :=
  t.x.cut.toValid.computed_correct.centers_eq t.x.cut.toValid t.E t.accepted

abbrev H := Paired.carrier t.x.q t.Z
abbrev read := Paired.read t.x.q t.Z
abbrev square := Wreath.square t.x.H.subtype
abbrev enter := Paired.enter t.x.q t.Z t.x.C t.W t.hw
abbrev pack := Paired.pack t.x.q t.Z t.x.C t.W t.hw
abbrev generators := Paired.generators t.x.q t.Z t.x.C t.W t.hw
abbrev relations := Paired.relations t.x.q t.Z t.x.C t.W t.hw
abbrev B := t.generators t.x.B
abbrev N := t.relations t.x.C.residual
abbrev C := Paired.chart t.x.q t.Z t.x.C t.W t.hw
abbrev top := t.x.Q.subtype.comp t.C.top
abbrev ht := Paired.same_top t.x.q t.Z t.x.C t.x.π t.x.cut.top (product_le _ _ _)
abbrev L := Paired.layout t.x.q t.Z t.x.C t.W t.hw t.x.L t.x.geometry.action t.ht
abbrev test := Centers.test t.x.q t.Z t.x.C t.W t.hw t.x.B

theorem mask (hm : t.x.L.Masked) : t.L.Masked :=
  Paired.masked t.x.q t.x.C t.x.π t.x.e t.E t.x.cut.toValid t.W t.hw t.x.L
    t.x.geometry.action t.ht hm

theorem gen : listGroup t.B = ⊤ :=
  Paired.generated t.x.q t.Z t.x.C t.W t.hw t.x.B t.x.gen

end Twin
end GI.Quartic.Large.Linear.Jobs.ChartRAM
