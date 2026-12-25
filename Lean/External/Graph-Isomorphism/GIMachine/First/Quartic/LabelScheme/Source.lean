module

public import GIMachine.First.Quartic.LabelScheme.Job

@[expose] public section

/-!
# Public input to the listed label compiler

The machine sees one unary upper bound and the shared actions and
names. Rates, ambient tables and both labelled sides only select the
proof budget of the semantic plan.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label GI.Tables.Fixed First.Labels
open GI.Faithful (Numbered)

structure Source where
  G : Type
  H : Type
  I : Type
  J : Type
  [outer : Group G]
  [inner : Group H]
  s : ℕ
  d : ℕ
  n : ℕ
  m : ℕ
  u : ℕ
  W : ℕ
  R : Numbered d s G
  S : Scope R H
  ρ : RightAction H (Fin n)
  σ : RightAction H (Fin m)
  P : Layer ρ σ
  M : Subgroup H
  K : Subgroup H
  T : Subgroup H
  z : Label.Input ρ Finset.univ M K T
  r : Rates
  t : Tables.Input G
  L : Side H I
  B : Side H J
  ho : ∀ j, Nat.card (P.children j).action.toPerm.range ≤ 2 ^ u
  ha : 1 ≤ (Finset.univ : Finset (Fin n)).card
  clusters : 2 ^ m ≤ W
  tuples : 2 ^ u ≤ W

attribute [instance] Source.outer Source.inner

namespace Source

variable (v : Source)

def mode := Policy.listed (p := v.P) v.ho
def plan := (v.z.build v.S v.r v.t v.L v.B v.mode v.ha).plan

def input := Codec.nat.put v.W ++ pair (Restriction.shared v.S.base v.P)
  (Restriction.names v.S.base v.z)

def output := profile v.S.base v.plan

def basis : Basis where
  G := v.G
  H := v.H
  s := v.s
  d := v.d
  n := v.n
  m := v.m
  u := v.u
  W := v.z.scale v.S v.r v.t v.L v.B v.m v.u
  U := v.W
  k := v.s ^ 2 + v.W + v.z.actors.gens.length + v.z.common.gens.length
  R := v.R
  S := v.S
  ρ := v.ρ
  σ := v.σ
  P := v.P
  h := v.mode.limits (v.z.degree v.S v.r v.t v.L v.B v.m v.u)
    (v.z.points_count v.S v.r v.t v.L v.B v.m v.u)
    (v.z.expansion v.S v.r v.t v.L v.B v.m v.u)
  hu := allowance_local.trans (v.z.expansion v.S v.r v.t v.L v.B v.m v.u)
  ho := v.ho
  clusters := v.clusters
  tuples := v.tuples
  search := by omega
  compressed := by omega

def part : Piece v.basis :=
  ⟨Finset.univ,v.M,v.K,v.T,v.z,v.ha,
    by change v.z.actors.gens.length ≤ v.basis.k; dsimp only [basis]; omega,
    by change v.z.common.gens.length ≤ v.basis.k; dsimp only [basis]; omega⟩

def initial := Job.active v.part

theorem initial_eq : v.initial.answer = v.output := rfl

end Source

end GI.RAM.First.Quartic.LabelScheme
