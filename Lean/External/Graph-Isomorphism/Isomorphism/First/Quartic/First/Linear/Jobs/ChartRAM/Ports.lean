module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Setting
public import GIReduce.Abelian.Types.Ordinary.Enumeration.LinearPanel
public import GIReduce.Abelian.Types.Ordinary.Enumeration.OrbitReturns

@[expose] public section

/-!
# The installed settings

The principal case uses the validity of the saved probe. This is the
only premise here that depends on a previous answer. The orbit case
uses the orbit geometry independently of the answer history.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central


def Setting.ofCut {d n s : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm s)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {K : I → Type}
    [∀ i, Group (K i)] [∀ i, Finite (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (C : Cover.Chart H Q I n) (L : C.Layout)
    (B : List H) (measure copies : ℕ) (r : GI.Abelian.Preliminary.Request H)
    (M : Lifts C.top r.left) (hk : M.kernel = Lifts.kernelList H.subtype Q.subtype C.top r.first)
    (hn : C.rows.Nodup) (h : (Query.ofChart C L B Q.subtype measure copies r).Source)
    (hc : C.Cut q π e C.relations) (ha : hc.Geometry L) (hg : GammaHat d G)
    (hp : Function.Surjective π) (m : Moves π e) (he : ∀ i j, Nonempty (K i ≃* K j))
    (U : Numbered d s Q) (ht : U.action = Q.subtype) : Setting where
  d := d
  n := n
  s := s
  H := H
  Q := Q
  I := I
  C := C
  L := L
  B := B
  measure := measure
  copies := copies
  r := r
  M := M
  kernel := hk
  nodup := hn
  gen := h.generated
  mask := h.toMaskSpec
  G := G
  K := K
  q := q
  π := π
  e := e
  cut := hc
  geometry := ha
  gamma := hg
  onto := hp
  moves := m
  uniform := he
  U := U
  top := ht

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

def principalSetting (L : First R t hd k) (b : L.Saved) (y : L.Chart)
    (hb : L.ProbeValid b) : Setting := by
  let q := L.task
  let F := L.frame
  let u := L.equation.source.inside
  let a := L.equation.live
  let he := L.exact
  exact Setting.ofCut (d := d) (H := q.PrincipalCover F u a) (Q := (q.top F).range)
    (L.presentation b) (q.principalLayout F u a he b) (q.principalGenerators F u a)
    j.measure (q.gamma F).length y (L.lifts b y) rfl (principal_nodup L b y)
    (principal_source L b y) (q.principal_cut F u a he b hb)
    (q.principal_geometry F u a he b hb) (q.principal_class F he)
    ((q.orbitProjection F).top_onto q.leaf.frame.action) (q.principal_moves F)
    (image_iso q.leaf.simple) (q.orbitNumbered F he) rfl

set_option maxHeartbeats 1150000 in
def orbitSetting (z : Orbit.Job R t e hd k) : Setting := by
  let y := z.data
  let q := y.task
  let F := y.frame
  let w := y.seed
  let b := y.live
  let he := y.exact
  exact Setting.ofCut (d := d) (H := q.OrbitCover F w) (Q := (q.top F).range)
    y.presentation (q.orbitLayout F w) y.input.gens j.measure (q.gamma F).length
    y.request (Orbit.lifts z) rfl (orbit_nodup z) (orbit_source z)
    (q.orbit_cut F w b) (q.orbit_geometry F w b y.equation.live)
    (q.orbitStructure_class F w b he) (q.orbitStructure F w b).top_onto
    (q.orbit_moves F w b) (q.orbit_uniform F w b) (q.orbitNumbered F he) rfl

end GI.Quartic.Large.Linear.Jobs.ChartRAM

