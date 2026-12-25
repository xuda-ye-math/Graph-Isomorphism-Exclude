module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Run
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.SidesRAM

@[expose] public section

/-!
# Semisimple algebras at a small root

The children of a small root with semisimple algebras and the blocks with
semisimple algebras after the first list test are instances of one case:
a transitive linear demand over the same centers with at most as many
indices as there are children. One procedure for this case serves both.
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

variable {c C : ℕ}

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

/-- A failed small root together with a semisimple demand over its centers. -/
structure SemisimpleCase (C : ℕ) (w : Site) (r : Hand) where
  d : Displayed w.x
  a : Part w
  h : a.Bounds
  A : a.q.DemandAt r
  lin : A.Linear
  b : A.size ≤ allowance w
  S : Tree.SmallRoot A (Fintype.card w.j.X) C
  n : ¬S.Passes a.q.gens
  E : a.q.DemandAt r
  linear : E.Linear
  size : E.size = A.size
  count : E.n ≤ S.child.n
  center : E.c E.first = S.child.c S.child.first
  semisimple : ∀ z, IsSemisimpleRing (E.rules.K z)

/-- The displayed data of a family of semisimple cases. -/
structure SemisimpleCase.Shown {α : Type} (f : entries.Steps c) (Γ : Context α) {w : α → Site}
    {r : Hand} (x : ∀ i, SemisimpleCase C (w i) r) : Prop where
  input : Input f Γ w (fun i => (x i).d)
  root : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).A)
  deck : CoverRAM.Display Γ (fun i => (x i).a.q.u) (fun i => (x i).S.deck)
  child : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).S.child)
  proj : Synchronization.Tree.ProjMap Γ (fun i => (x i).S.proj)
  demand : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).E)

/-- A procedure for semisimple demands at a failed small root. -/
abbrev Pencils (c C : ℕ) :=
  ∀ {w : Site} {r : Hand} (x : SemisimpleCase C w r), Reduction.Result x.a c

def Pencils.Renders (k : Pencils c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c} {r : Hand}
      (x : ∀ i, SemisimpleCase C (w i) r),
    SemisimpleCase.Shown f Γ x →
    Reduction.Delivered f Γ w (fun i => (x i).a) (fun i => k (x i))

variable (k : Pencils c C)

/-- Semisimple children of a small root. -/
def Pencils.children : SmallSemisimple c C :=
  fun d a h _ A lin b S n ss =>
    k ⟨d,a,h,A,lin,b,S,n,S.child,S.lin,S.size,le_rfl,rfl,ss⟩

theorem Pencils.children_renders {k : Pencils c C} (hk : k.Renders) :
    SmallSemisimple.Renders k.children := by
  intro α Γ w d f a h r A lin b S n ss v u D B P
  exact hk (fun i => ⟨d i,a i,h i,A i,lin i,b i,S i,n i,(S i).child,(S i).lin,(S i).size,
    le_rfl,rfl,ss i⟩) ⟨v,u,D,B,P,B⟩

namespace RadicalCase

variable {T : SideList} {w : Site} {r : Hand} (x : RadicalCase C w r) (s : x.BlockPass T)

/-- The blocks with semisimple algebras as a semisimple case. -/
def simple (z : x.BlockSimple s) : SemisimpleCase C w r where
  d := x.d
  a := x.a
  h := x.h
  A := x.A
  lin := x.lin
  b := x.b
  S := x.S
  n := x.n
  E := x.joined s
  linear := Tree.liftDemandDet_linear x.relaxed (x.a.q.localBasis r) x.a.q.gens x.a.q.top
    (x.blocks T) (x.blocks_le T) s (Tree.radicalDemand_linear x.S.child x.hr x.S.lin)
  size := (Tree.liftDemandDet_size x.relaxed (x.a.q.localBasis r) x.a.q.gens x.a.q.top
    (x.blocks T) (x.blocks_le T) s).trans x.S.size
  count := Tree.blockDeck_size_le x.relaxed x.a.q.gens x.a.q.top _
  center := Tree.liftDemandDet_first_center x.relaxed x.a.q.gens x.a.q.top
    (x.a.q.localBasis r) (x.blocks T) (x.blocks_le T) s
    (Tree.blockDeck_unitBase x.relaxed x.a.q.gens x.a.q.top _)
  semisimple := semisimple_of_jacobson (x.joined s) z

end RadicalCase

variable {T : SideList}

/-- Blocks with semisimple algebras after the first list test. -/
def Pencils.blocks : BlockSemisimple T c C := fun x s z => k (x.simple s z)

theorem Pencils.blocks_renders {k : Pencils c C} (hT : T.Renders) (hk : k.Renders) :
    BlockSemisimple.Renders (T := T) k.blocks := by
  intro α Γ w f r x s z h
  exact hk (fun i => (x i).simple (s i) (z i))
    ⟨h.input,h.root,h.deck,h.child,h.proj,RadicalCase.joinedListed hT h s⟩

/-- The whole procedure for a failed small root from its three remaining parts. -/
def SmallFailed.assembled (k₁ : BlockFailed firstSides c C)
    (k₃ : CenterFailed firstSides c C) : SmallFailed c C :=
  SmallFailed.split k.children (SmallRadical.staged k₁ k.blocks k₃)

theorem SmallFailed.assembled_renders {k : Pencils c C} {k₁ : BlockFailed firstSides c C}
    {k₃ : CenterFailed firstSides c C} (hk : k.Renders) (h₁ : k₁.Renders) (h₃ : k₃.Renders) :
    SmallFailed.Renders (SmallFailed.assembled k k₁ k₃) :=
  SmallFailed.split_renders (Pencils.children_renders hk)
    (SmallRadical.staged_renders firstSides_renders h₁
      (Pencils.blocks_renders firstSides_renders hk) h₃)

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
