module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Ready
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Square

@[expose] public section

/-!
# From an active restriction to its exact initial work item

The ambient certified scale is confined to the proof of the plan.
The machine sees a search allowance B, a threshold, the two action
columns, the active roster and the two lists of initial names.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace Rule

variable {G H : Type} [Group G] [Group H] {s d n m W u : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {P : Layer ρ σ} {A C : Finset (Fin n)} {M K T : Subgroup H}
    (mode : Active P A d u)

open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (modeCode)
open GI.Graph.FirstPlans.Frame.Layers.Active (runtimeWidth)

theorem threshold_eq :
    threshold mode = if modeCode mode = 0 then 0 else
      if modeCode mode = 3 then runtimeWidth mode else n := by
  cases mode with
  | standard b => cases b <;> rfl
  | letters _ _ => rfl
  | mixed _ => rfl

variable (hs : s ^ 2 ≤ W) (hn : n ≤ W) (hw : allowance m u ≤ W)

include mode hs hn hw in
theorem limits : Limits P s d W := by
  cases mode with
  | standard b => exact b.limits hs hn hw
  | mixed hm => exact hm.limits hs hn hw
  | letters short _ =>
    exact ⟨hs,hn,allowance_clusters.trans hw,fun j hj =>
      False.elim ((Nat.not_lt_of_le (short j)) hj)⟩

theorem build_eq (S : Scope R H) (z : Label.Input ρ A M K T) (ha : 1 ≤ A.card) :
    let h := limits mode hs hn hw
    (z.clustersOn S P h (atCluster mode S h (allowance_local.trans hw)) ha
      (Finset.Subset.refl _)).plan = (mode.build S hs hn hw z ha).plan := by
  cases mode with
  | standard b => cases b <;> rfl
  | letters _ _ => rfl
  | mixed _ => rfl

end Rule

namespace Initial

variable (p : Problem)

abbrev source := p.z.problem p.S
abbrev side := Label.Orbit.rows p.S p.τ p.i

def basis : FrameInfo where
  G := p.x.G
  H := p.H
  s := p.x.s
  d := p.x.d
  n := p.n
  m := p.m
  u := p.u
  W := p.z.scale p.S p.x.r p.x.t
  U := p.B
  k := p.x.s ^ 2 + p.B + (source p).actors.gens.length + (source p).common.gens.length
  R := p.x.R
  S := p.S
  ρ := p.ρ
  σ := p.σ
  P := p.P
  root := p.A
  mode := p.z.mode
  h := Rule.limits p.z.mode
    ((source p).degree p.S p.x.r p.x.t (side p) (side p) p.m p.u)
    ((source p).points_count p.S p.x.r p.x.t (side p) (side p) p.m p.u)
    ((source p).expansion p.S p.x.r p.x.t (side p) (side p) p.m p.u)
  hu := allowance_local.trans
    ((source p).expansion p.S p.x.r p.x.t (side p) (side p) p.m p.u)
  clusters := allowance_clusters.trans p.area
  tuples := allowance_local.trans p.area
  search := by omega
  compressed := by omega

def part : Parcel (basis p) :=
  ⟨p.A,_,_,_,source p,p.z.positive,Finset.Subset.refl _,
    by change (source p).actors.gens.length ≤ (basis p).k; dsimp only [basis]; omega,
    by change (source p).common.gens.length ≤ (basis p).k; dsimp only [basis]; omega⟩

def initial := WorkItem.active (part p)
def output := profile p.base (p.z.build p.S p.x.r p.x.t).plan

theorem initial_eq : (initial p).answer = output p := by
  apply congrArg (profile p.base)
  exact Rule.build_eq p.z.mode
    ((source p).degree p.S p.x.r p.x.t (side p) (side p) p.m p.u)
    ((source p).points_count p.S p.x.r p.x.t (side p) (side p) p.m p.u)
    ((source p).expansion p.S p.x.r p.x.t (side p) (side p) p.m p.u)
    p.S (source p) p.z.positive

end Initial

end GI.Quartic.TableRAM.Primitive.Labelled.Plan

