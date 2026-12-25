module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.SingleCalls
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Exact
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.General
public import Isomorphism.First.Quartic.Diagonal.Square

@[expose] public section

/-!
# The paired ordinary action at a selected row

The first doubling keeps pairs with common top, with separate
labels and residual lists for both halves. The subsequent center
test uses the smaller group and the shared labels of `Twin`.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

structure Pairing where
  x : ChartRAM.Setting
  selected : x.C.selected = true

namespace Pairing

variable (t : Pairing)

abbrev center : Twin := ⟨t.x,t.selected⟩
abbrev E := t.center.E
abbrev Z := t.x.π.ker
abbrev W := t.x.C.roots

instance rowNormal (i : t.x.I) : (t.E i).Normal := t.center.normal i

theorem accepted (i : t.x.I) : GI.Abelian.Heavy.Accept (t.E i) := t.center.accepted i

instance normal : (product t.x.π t.x.e t.E).Normal := t.x.moves.accepted t.accepted

theorem hw : listGroup t.W = t.Z.comap t.x.q := by
  rw [W,t.x.C.generated,t.x.cut.top,MonoidHom.comap_ker]

abbrev H := Paired.carrier t.x.q t.Z
abbrev read := Paired.read t.x.q t.Z
abbrev square := Wreath.square t.x.H.subtype
abbrev enter := Paired.enter t.x.q t.Z t.x.C t.W t.hw
abbrev pack := Paired.pack t.x.q t.Z t.x.C t.W t.hw
abbrev generators := Paired.generators t.x.q t.Z t.x.C t.W t.hw
abbrev B := t.generators t.x.B
abbrev N := GeneralPair.residual t.x.q t.x.C t.x.π t.hw t.x.C.residual
abbrev C := GeneralPair.chart t.x.q t.x.C t.x.π t.hw
abbrev top := t.x.Q.subtype.comp t.C.top
abbrev L := GeneralPair.layout t.x.q t.x.C t.x.π t.x.cut.top t.hw t.x.L t.x.geometry.action
abbrev hN := t.x.cut.toValid.residual_eq t.accepted
abbrev cut := GeneralPair.cut t.x.q t.x.C t.x.π t.x.e t.E t.x.cut.toValid t.hw
  t.x.C.residual t.hN
abbrev geometry := GeneralPair.geometry t.x.q t.x.C t.x.π t.x.e t.E t.x.cut.toValid t.hw
  t.x.C.residual t.hN t.x.L t.x.geometry.action t.x.geometry.degree t.x.geometry.linked
  t.x.geometry.rows
abbrev Pair := GeneratorCoset (t.x.H × t.x.H)
abbrev TestPair := Test (t.x.H × t.x.H)
abbrev test := GeneralCenters.test t.x.q t.Z t.x.C t.W t.hw
abbrev encode := GeneralCenters.encode t.x.q t.Z t.x.C t.W t.hw

theorem gen : listGroup t.B = ⊤ :=
  Paired.generated t.x.q t.Z t.x.C t.W t.hw t.x.B t.x.gen

theorem mask (hm : t.x.L.Masked) (he : t.x.C.EmptyClip) : t.L.Masked :=
  GeneralPair.masked t.x.q t.x.C t.x.π t.x.e t.x.cut.toValid t.hw t.x.L t.x.geometry.action hm he

theorem gamma : GammaHat t.x.d (Double.Fiber t.x.π) :=
  (Wreath.product_class t.x.gamma t.x.gamma).subgroup _

structure Input {α : Type} (Γ : Formula.Context α) (t : α → Pairing) : Prop where
  chart : ChartRAM.Given Γ (fun i => (t i).x)

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {t : α → Pairing} (h : Input Γ t)

include h

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun i => t (e i)) :=
  ⟨h.chart.reindex e⟩

theorem liftFin (n : α → ℕ) : Input (Γ.bindFin n) (fun z => t z.1) :=
  ⟨h.chart.liftFin n⟩

theorem degree : Num Γ (fun i => (t i).x.n + (t i).x.n) :=
  h.chart.data.degree.add h.chart.data.degree

theorem twin : Twin.Input Γ (fun i => (t i).center) := ⟨h.chart⟩

end Input

end Pairing

end GI.Quartic.Large.Linear.Jobs.AttachRAM
