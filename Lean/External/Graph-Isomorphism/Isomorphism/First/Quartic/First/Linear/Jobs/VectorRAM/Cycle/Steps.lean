module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Projected
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cuts.Output

@[expose] public section

/-!
# Semantic branches of a single cyclic-core round

The first scan can end the round immediately. Otherwise the centralizer
and its projected radical determine a single stopping bit. The proof of
the first scan failure is reused when invoking the local test.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

namespace Cycle

open GI.Quartic

variable {q : Jobs.Transport.Query}

variable (s : State q)

abbrev first := q.A.candidateOf (innerCenter s.E) s.stage.center_normal s.base.gens s.base.image

theorem one (e : (first s).scan = none) : s.OneType :=
  (q.A.candidateOf_none _ _ _ s.base.image).mp e

abbrev rad (h : s.OneType) := s.radical (s.central h)
abbrev done (h : s.OneType) := s.check (rad s h) 0 = true
abbrev nextState (h : s.OneType) (he : ¬done s h) := s.advance (rad s h) h he

abbrev prepared (h : s.OneType) (he : done s h) :=
  let _ : (innerCenter s.E).Normal := Subgroup.Normal.of_map_subtype s.stage.center_normal
  q.A.prepareCore (s.stop (rad s h) he) s.base.gens s.base.generated
    (s.central h).gens (s.central h).generated

theorem immediate (r : q.A.Restriction) (e : (first s).scan = some r) :
    s.round = .inl (.inr r) := by
  dsimp only [CoreSearch.round]
  split
  · rename_i t ht
    exact congrArg (fun v => Sum.inl (Sum.inr v)) (Option.some.inj (ht.symm.trans e))
  · rename_i ht
    exact (Option.some_ne_none _ (e.symm.trans ht)).elim

theorem finish (e : (first s).scan = none) (h : s.OneType) (he : done s h) :
    s.round = .inl (prepared s h he) := by
  dsimp only [CoreSearch.round]
  split
  · rename_i t ht
    exact (Option.some_ne_none _ (ht.symm.trans e)).elim
  · split
    · rfl
    · rename_i bad
      exact (bad he).elim

theorem advance (e : (first s).scan = none) (h : s.OneType) (he : ¬done s h) :
    s.round = .inr (nextState s h he) := by
  dsimp only [CoreSearch.round]
  split
  · rename_i t ht
    exact (Option.some_ne_none _ (ht.symm.trans e)).elim
  · split
    · rename_i bad
      exact (he bad).elim
    · rfl

end Cycle

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

