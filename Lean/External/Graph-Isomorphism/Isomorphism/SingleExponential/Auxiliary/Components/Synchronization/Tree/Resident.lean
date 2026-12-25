module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Large
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Restore
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Rows
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Choose

@[expose] public section

/-!
# The rows held between consecutive level tests

A successful test replaces all child rows by one row per parent.
Its group action is the action of the parent deck. The base center
is fixed throughout the scan, including after recovery from the
generator record.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.RAM.Quartic.Aligned.Common


section

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W]
    [Finite W] {P R : Family (ZMod p) G W} {x y : W} {d : Hand}

structure Resident (A : Demand P R x y d) (E : Deck G) where
  c : E.Index → (vertex P R d).Center
  rules : Leaves (vertex P R d).motion E.action c
  source : ∀ {g u r} (h : Pass P R x x g u r) i,
    (vertex P R d).correction (c i) (allowed d h) ∈ rules.S i g
  target : ∀ {g u r} (h : Pass P R x y g u r) i,
    (vertex P R d).correction (c i) (allowed d h) ∈ rules.T i g
  center : ∀ j, c j = deckCenter A E j
  linear : ∀ z, Subalgebra.center (ZMod p) (Corner (c z)) ≤ rules.K z

open GI.Auxiliary.SingleExponential.Components.Synchronization in
private theorem passes_congr {E D : Deck G} {c : E.Index → (vertex P R d).Center}
    {c₁ c₂ : D.Index → (vertex P R d).Center}
    (L : Level (vertex P R d).motion E.action c D.action c₁)
    (M : Level (vertex P R d).motion E.action c D.action c₂)
    (e : c₁ = c₂) (f : ∀ i, L.mem i = M.mem i)
    (T : Leaves (vertex P R d).motion E.action c) (l : List G) :
    L.Successful T l ↔ M.Successful T l := by
  subst c₂
  have h : L = M := by
    cases L
    cases M
    congr
    exact funext f
  rw [h]

namespace Resident

variable {A : Demand P R x y d} {E : Deck G} (B : Resident A E)

def raw : Demand P R x y d where
  n := E.size
  pos := List.length_pos_of_mem (E.complete (QuotientGroup.mk 1))
  action := E.action
  trans := E.trans
  c := B.c
  rules := B.rules
  source := B.source
  target := B.target

def ofPull (h : A.Linear) (hK : E.J ≤ leafStab A) : Resident A E where
  c := (pullbackDemand A E hK).c
  rules := (pullbackDemand A E hK).rules
  source := (pullbackDemand A E hK).source
  target := (pullbackDemand A E hK).target
  center := leafOf_center A E
  linear := pullbackDemand_linear A E hK h

theorem base_eq (he : UnitBase E) : B.c (deckBase E) = A.c A.first := by
  rw [B.center]
  change (vertex P R d).labels.act (A.c A.first) (E.rep (deckBase E)) = _
  rw [he, (vertex P R d).labels.act_one]

theorem size (he : UnitBase E) : B.raw.size = A.size := by
  change finrank (ZMod p) (Corner (B.c (deckBase E))) = _
  rw [B.base_eq he]

end Resident
end

namespace Resident

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] [Finite W] {d : Hand}
    (q : Comparison p G X W) {A : Demand q.P q.R q.x.val q.y.val d}
    [DecidableEq G] {E D : Deck G} (B : Resident A E)

def child := recover q B.raw

theorem lin : (B.child q).Linear := B.linear

def below (he : UnitBase E) (hd : UnitBase D) (hle : E.J ≤ D.J)
    (hj : D.J ≤ centerStab A) : Below A D where
  child := B.child q
  lin := B.lin q
  size := B.size he
  proj := proj E D
  proj_eq := proj_equivariant hd hle
  proj_center w := (B.center w).trans (deckCenter_proj A hd hj w)
  surj := proj_surjective he hd hle
  k := E.J.relIndex D.J
  card := proj_fiber_ncard he hd hle

def tests := q.relax d (B.child q) (B.lin q)

theorem tests_center (he : UnitBase E) :
    centerStab (B.tests q).result = centerStab A := by
  change (vertex q.P q.R d).labels.stabilizer (B.c (deckBase E)) = _
  rw [B.base_eq he]

theorem tests_deck (he : UnitBase E) (D : Deck G) :
    deckCenter (B.tests q).result D = deckCenter A D := by
  funext z
  change D.origin (vertex q.P q.R d).labels (B.c (deckBase E)) z = _
  rw [B.base_eq he]
  rfl

theorem admits (he : UnitBase E) (hj : D.J ≤ centerStab A) :
    D.J ≤ centerStab (B.tests q).result := hj.trans_eq (B.tests_center q he).symm

def Passes (he : UnitBase E) (hj : D.J ≤ centerStab A) : Prop :=
  (deckLevel (B.tests q).result D (B.admits q he hj)).Successful
    (B.tests q).result.rules q.gens

theorem passes_iff (he : UnitBase E) (hd : UnitBase D) (hle : E.J ≤ D.J)
    (hj : D.J ≤ centerStab A) :
    B.Passes q he hj ↔
      ((B.below q he hd hle hj).level hj).Successful (B.tests q).result.rules q.gens :=
  passes_congr (E := E) (D := D) (c := B.c)
    (deckLevel (B.tests q).result D (B.admits q he hj))
    ((B.below q he hd hle hj).level hj) (B.tests_deck q he D)
    (fun i => (proj_fiber_eq_subset he hd hle i).symm) _ _

def lift (he : UnitBase E) (hj : D.J ≤ centerStab A) (h : B.Passes q he hj) :=
  liftDemandDet (B.tests q).result (q.localBasis d) q.gens q.top D (B.admits q he hj) h

def ofLift (he : UnitBase E) (hj : D.J ≤ centerStab A) (h : B.Passes q he hj) :
    Resident A D where
  c := (B.lift q he hj h).c
  rules := (B.lift q he hj h).rules
  source := (B.lift q he hj h).source
  target := (B.lift q he hj h).target
  center := congrFun (B.tests_deck q he D)
  linear := liftDemandDet_linear _ _ _ _ _ _ _ ((B.tests q).linear (B.lin q))

end Resident

section

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    [∀ i, DecidableEq (G i)] {E : ∀ i, Deck (G i)}

theorem Resident.read (B : ∀ i, Resident (A i) (E i))
    (h : Listed Γ q d A) (disp : CoverRAM.Display Γ (fun i => (q i).u) E)
    (w : Word Γ (fun i => record (q i) (B i).raw)) :
    Listed Γ q d (fun i => (B i).child (q i)) := by
  refine record_read (A := fun i => (B i).raw) h.known disp.shown ?_ w
  intro β Δ e inc j hj
  refine (deckCenterWord (h.weaken inc) (disp.weaken inc) j hj).congr ?_
  intro i
  exact congrArg (fun z => vector (q (e i)).ambient.2 z.val.val)
    ((B (e i)).center (j i)).symm

end

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
