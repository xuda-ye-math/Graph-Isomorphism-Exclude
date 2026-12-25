module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Natural
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Resize
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Relay

@[expose] public section

/-!
# The local query and the direct branch trace

The order-based builder always chooses a single joint labelling.
Both the charged setup and the final projection are silent. The
local execution thus accounts for all requests, in their original
order and with the original physical responses.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open SessionPort GI.Tables.Fixed.Joint

theorem runMerge {G H : Type} [Group G] [Group H] {d s : ℕ} {R : Numbered d s G}
    (S : Scope R H) (t : Tables.Input G) (j : Job s H) (r : Rates) (hd : 1 ≤ d)
    (z : (Section.ofJob S j).Labels) (h : Fits R z.extra r t) (f : Fixed.Replies R r t) :
    (Builder.merge S t j r hd z h).run f =
      (Builder.aligned j).restore S ((z.projection ((Builder.aligned j).nested S)).descend
        ((z.inner ((Builder.aligned j).nested S) r hd ((Builder.aligned j).restricted S)).run
          (Joint.induced R z.extra r t z.localInput h f))) := by
  unfold Builder.merge Labelling.solve
  rw [Query.run_bind,Query.run,Query.run,Query.run_bind,Query.run]
  exact congrArg (fun y => (Builder.aligned j).restore S
    ((z.projection ((Builder.aligned j).nested S)).descend y))
    (Joint.relay_run R z.extra r t z.localInput h
      (z.inner ((Builder.aligned j).nested S) r hd ((Builder.aligned j).restricted S)) f)

private theorem requestsMerge {G H : Type} [Group G] [Group H] {d s : ℕ} {R : Numbered d s G}
    (S : Scope R H) (t : Tables.Input G) (j : Job s H) (r : Rates) (hd : 1 ≤ d)
    (z : (Section.ofJob S j).Labels) (h : Fits R z.extra r t) (f : Fixed.Replies R r t) :
    (Builder.merge S t j r hd z h).requests f =
      (Joint.relay R z.extra r t z.localInput h
        (z.inner ((Builder.aligned j).nested S) r hd ((Builder.aligned j).restricted S))).requests f := by
  unfold Builder.merge Labelling.solve
  rw [Query.requests_bind,Query.requests,Query.requests,List.append_nil,
    Query.requests_bind,Query.requests,List.append_nil]
  rfl

namespace Scene

variable {r : Rates} {a : ℕ} (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U)

abbrev level : Level :=
  ⟨x.d,x.s,x.G,x.R,x.R,rfl,Prefix.rates (Prefix.baseRates r a) a,x.t,13,
    Power.here _ _ _,x.f,x.script⟩

abbrev directJob := First.Direct.job x.y x.factor h
abbrev alignment := Builder.aligned (x.directJob h)
abbrev parent := (x.alignment h).nested x.y.scope
abbrev cells := (x.alignment h).restricted x.y.scope

open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (one_eq fits body)

abbrev middle : Session := ⟨x.d,x.s,x.G,x.R,x.t,OrderLocator.finalRates r a,
  x.level.inner.f,x.level.inner.script⟩

abbrev corridor : Corridor :=
  ⟨x.middle,(x.chosen h).extra,(x.chosen h).localInput, fits r x.hd x.aut x.y x.factor h⟩

abbrev inner := (x.corridor h).inner

abbrev localTask :=
  (x.chosen h).inner (x.parent h) (OrderLocator.finalRates r a)
    ((by decide : 1 ≤ 5).trans x.hd) (x.cells h)

abbrev shifted := (x.corridor h).lift (x.localTask h)

abbrev rawTask : x.level.inner.Program (Answer x.carrier) :=
  (Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian.one
    r x.hd x.aut x.y x.factor h).bind fun y => .done (shrink x.base y)

theorem direct_eq : x.direct h = x.level.lift (x.rawTask h) := rfl

set_option maxHeartbeats 800000 in
theorem raw_requests : (x.rawTask h).requests x.level.inner.f =
    (x.shifted h).requests x.level.inner.f := by
  simp only [rawTask,one_eq,body,Query.requests_bind,Query.requests,List.append_nil]
  exact requestsMerge x.y.scope x.t (x.directJob h) (OrderLocator.finalRates r a)
    ((by decide : 1 ≤ 5).trans x.hd) (x.chosen h) (fits r x.hd x.aut x.y x.factor h) x.middle.f

theorem direct_visible : x.x.visible (x.direct h) = (x.inner h).visible (x.localTask h) := by
  rw [direct_eq]
  refine (x.level.visible _).trans (Eq.trans ?_ ((x.corridor h).visible (x.localTask h)))
  exact congrArg (List.flatMap x.level.inner.script) (x.raw_requests h)

abbrev project := (x.chosen h).projection (x.parent h)
abbrev innerResult := (x.localTask h).run (x.inner h).f

theorem merge_output :
    (Builder.merge x.y.scope x.t (x.directJob h) (OrderLocator.finalRates r a)
      ((by decide : 1 ≤ 5).trans x.hd) (x.chosen h)
      (fits r x.hd x.aut x.y x.factor h)).run x.middle.f =
      (x.alignment h).restore x.y.scope ((x.project h).descend (x.innerResult h)) := by
  exact runMerge x.y.scope x.t (x.directJob h) (OrderLocator.finalRates r a) _ (x.chosen h)
    (fits r x.hd x.aut x.y x.factor h) x.middle.f

theorem direct_output : (x.direct h).run x.f =
    shrink x.base ((x.alignment h).restore x.y.scope ((x.project h).descend (x.innerResult h))) := by
  rw [direct_eq]
  refine (x.level.output _).trans ?_
  simp only [rawTask,one_eq,Query.run_bind,Query.run,body]
  exact congrArg (shrink x.base) (x.merge_output h)

end Scene
end GI.Quartic.TableRAM.Primitive

