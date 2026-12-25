module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Split
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Decks

@[expose] public section

/-!
# The two list tests for children with nonzero radical

Relax the children to their radical algebras and require one map on every
block of children. On success the blocks carry a new transitive demand. If
its algebras again have nonzero radical, relax once more and require one map
at every center. Success of both tests returns independent comparisons at
the centers. The three other outcomes are left to their own procedures.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

/-- Every corner at an endpoint of a comparison is simple. -/
instance cornerSimpleAt {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X]
    [DecidableEq X] [Ring W] [Algebra (ZMod p) W] (q : Comparison p G X W) (d : Hand)
    (c : (vertex q.P q.R d).Center) : IsSimpleRing (Corner c) := by
  cases d
  · exact @cornerSimple _ _ q.first c
  · exact @cornerSimple _ _ q.second c

variable {c C : ℕ}

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

/-- A choice of a generator list inside the center stabilizer of every demand. -/
structure SideList where
  list : ∀ {w : Site}, Displayed w.x → ∀ (a : Part w) {r : Hand}, a.q.DemandAt r → List w.x.K
  le : ∀ {w : Site} (d : Displayed w.x) (a : Part w) {r : Hand} (B : a.q.DemandAt r),
    listGroup (list d a B) ≤ Tree.centerStab B

/-- The physical contract of a choice of lists. -/
def SideList.Renders (T : SideList) : Prop :=
  ∀ {c : ℕ} {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
      {f : entries.Steps c} (a : ∀ i, Part (w i)) {r : Hand} (B : ∀ i, (a i).q.DemandAt r),
    Input f Γ w d → Listed Γ (fun i => (a i).q) r B →
    PermList Γ (fun i => (T.list (d i) (a i) (B i)).map (a i).q.u)

/-- A failed small root whose children have nonzero radical. -/
structure RadicalCase (C : ℕ) (w : Site) (r : Hand) where
  d : Displayed w.x
  a : Part w
  h : a.Bounds
  A : a.q.DemandAt r
  lin : A.Linear
  b : A.size ≤ allowance w
  S : Tree.SmallRoot A (Fintype.card w.j.X) C
  n : ¬S.Passes a.q.gens
  hr : Ring.jacobson (S.child.rules.K S.child.first) ≠ ⊥

namespace RadicalCase

variable {w : Site} {r : Hand} (x : RadicalCase C w r) (T : SideList)

/-- The children relaxed to their radical algebras. -/
abbrev relaxed : x.a.q.DemandAt r := radicalDemand x.S.child x.hr

/-- The deck of blocks of children. -/
abbrev blocks : Deck w.x.K :=
  Tree.blockDeck x.relaxed x.a.q.gens x.a.q.top (T.list x.d x.a x.S.child)

theorem blocks_le : (x.blocks T).J ≤ Tree.centerStab x.relaxed :=
  Tree.blockDeck_le x.relaxed x.a.q.gens x.a.q.top _ (T.le x.d x.a x.S.child)

/-- One map on every block of children. -/
def BlockPass : Prop :=
  (Tree.deckLevel x.relaxed (x.blocks T) (x.blocks_le T)).Successful x.relaxed.rules x.a.q.gens

variable {T}

/-- The demand on the blocks after a successful first test. -/
abbrev joined (s : x.BlockPass T) : x.a.q.DemandAt r :=
  Tree.liftDemandDet x.relaxed (x.a.q.localBasis r) x.a.q.gens x.a.q.top (x.blocks T)
    (x.blocks_le T) s

/-- The radical of the algebras on the blocks vanishes. -/
abbrev BlockSimple (s : x.BlockPass T) : Prop :=
  Ring.jacobson ((x.joined s).rules.K (x.joined s).first) = ⊥

/-- The blocks relaxed to their radical algebras. -/
abbrev again (s : x.BlockPass T) (z : ¬x.BlockSimple s) : x.a.q.DemandAt r :=
  radicalDemand (x.joined s) z

/-- The deck of centers. -/
abbrev centers (s : x.BlockPass T) (z : ¬x.BlockSimple s) : Deck w.x.K :=
  Tree.centerDeck (x.again s z) x.a.q.gens x.a.q.top

/-- One map at every center. -/
def CenterPass (s : x.BlockPass T) (z : ¬x.BlockSimple s) : Prop :=
  (Tree.deckLevel (x.again s z) (x.centers s z) le_rfl).Successful (x.again s z).rules
    x.a.q.gens

/-- The demand on the centers after both tests. -/
abbrev final (s : x.BlockPass T) (z : ¬x.BlockSimple s) (t : x.CenterPass s z) :
    x.a.q.DemandAt r :=
  Tree.liftDemandDet (x.again s z) (x.a.q.localBasis r) x.a.q.gens x.a.q.top (x.centers s z)
    le_rfl t

theorem final_successful (s : x.BlockPass T) (z : ¬x.BlockSimple s) (t : x.CenterPass s z) :
    Common.Successful (x.final s z t).rules x.a.q.gens :=
  Tree.liftDemandDet_common_successful (x.again s z) (x.a.q.localBasis r) x.a.q.gens
    x.a.q.top (x.centers s z) le_rfl t rfl

/-- The displayed data of a family of cases. -/
structure Shown {α : Type} (f : entries.Steps c) (Γ : Context α) {w : α → Site}
    {r : Hand} (x : ∀ i, RadicalCase C (w i) r) : Prop where
  input : Input f Γ w (fun i => (x i).d)
  root : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).A)
  deck : CoverRAM.Display Γ (fun i => (x i).a.q.u) (fun i => (x i).S.deck)
  child : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).S.child)
  proj : Synchronization.Tree.ProjMap Γ (fun i => (x i).S.proj)

end RadicalCase

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
