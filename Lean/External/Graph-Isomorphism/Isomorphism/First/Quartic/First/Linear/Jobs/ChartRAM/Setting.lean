module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matched
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Motion
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Origins
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Frame

@[expose] public section

/-!
# A common semantic setting for both chart ports

The chart may reach the cheap branch or the three-stage branch.
Only the latter needs a selected layer. Its witness, row isomorphisms
and normality proofs agree with the controller's selection. They do
not supply any further data to the RAM.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central


structure Setting where
  d : ℕ
  n : ℕ
  s : ℕ
  H : Subgroup (Perm n)
  Q : Subgroup (Perm s)
  I : Type
  [dec : DecidableEq I]
  [index : Fintype I]
  C : Cover.Chart H Q I n
  L : C.Layout
  B : List H
  measure : ℕ
  copies : ℕ
  r : GI.Abelian.Preliminary.Request H
  M : Lifts C.top r.left
  kernel : M.kernel = Lifts.kernelList H.subtype Q.subtype C.top r.first
  nodup : C.rows.Nodup
  gen : listGroup B = ⊤
  mask : (Query.ofChart C L B Q.subtype measure copies r).MaskSpec
  G : Type
  [group : Group G]
  K : I → Type
  [groups : ∀ i, Group (K i)]
  [finite : ∀ i, Finite (K i)]
  q : H →* G
  π : G →* Q
  e : π.ker ≃* (∀ i, K i)
  cut : C.Cut q π e C.relations
  geometry : cut.Geometry L
  gamma : GammaHat d G
  onto : Function.Surjective π
  moves : Moves π e
  uniform : ∀ i j, Nonempty (K i ≃* K j)
  U : Numbered d s Q
  top : U.action = Q.subtype

attribute [instance] Setting.dec Setting.index Setting.group Setting.groups Setting.finite

namespace Setting

variable (x : Setting)

abbrev X := Query.ofChart x.C x.L x.B x.Q.subtype x.measure x.copies x.r

theorem computed : x.X.Computed x.M := by
  refine ⟨x.Q.subtype_injective,?_⟩
  change x.M.kernel = Lifts.kernelList x.C.view.ρ.toPerm x.Q.subtype x.C.top x.r.first
  rw [x.geometry.action,x.kernel]


def layer (hs : x.C.selected = true) : Layer := by
  let hc := x.cut.toValid
  let δ := (hc.selected_iff.mp hs).choose
  let E := (hc.accepted hs x.uniform).choose
  letI : ∀ i, (E i).Characteristic := (hc.accepted hs x.uniform).choose_spec.choose
  have ha : ∀ i, GI.Abelian.Heavy.Accept (E i) :=
    (hc.accepted hs x.uniform).choose_spec.choose_spec
  have norm : ∀ i, (E i).Normal := fun _ => inferInstance
  let rows : Match.Common x.π x.e (x.K δ) :=
    ⟨x.moves,fun i => (x.uniform i δ).some,x.geometry.rows δ⟩
  exact {
    X := x.X
    d := x.d
    dec := inferInstanceAs (DecidableEq x.H)
    index := x.index
    nodup := x.nodup
    gen := x.gen
    G := x.G
    K := x.K
    groups := x.groups
    finite := x.finite
    q := x.q
    π := x.π
    e := x.e
    valid := hc
    linked := x.geometry.linked
    gamma := x.gamma
    onto := x.onto
    E := E
    normal := norm
    target := x.groups δ
    accepted := ha
    T := x.K δ
    common := rows }

end Setting

structure Given {α : Type} (Γ : Context α) (x : α → Setting) : Prop where
  data : Data Γ (fun i => (x i).X)
  degree : Num Γ (fun i => (x i).d)
  work : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (x i).d)

namespace Given

variable {α β : Type} {Γ : Context α} {x : α → Setting} (h : Given Γ x)

include h

theorem liftFin (n : α → ℕ) : Given (Γ.bindFin n) (fun z => x z.1) :=
  ⟨h.data.liftFin n,h.degree.liftFin n,h.work.liftFin n⟩

theorem reindex (e : β → α) : Given (Γ.reindex e) (fun z => x (e z)) :=
  ⟨h.data.reindex e,h.degree.reindex e,h.work.reindex e⟩

theorem selected : Num Γ (fun i => bit ((x i).C.selected = true)) :=
  letI : ∀ i, DecidableEq (x i).X.H := fun i => inferInstanceAs (DecidableEq (x i).H)
  h.data.selected (fun i => (x i).mask)

theorem control (hs : ∀ i, (x i).C.selected = true) :
    Control Γ (fun i => (x i).layer (hs i)) :=
  ⟨h.data,fun i => (x i).mask,h.work⟩

end Given
end GI.Quartic.Large.Linear.Jobs.ChartRAM

