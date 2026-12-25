module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.PencilGoals
public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.Blocks
public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.RuleJob
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Choose

@[expose] public section

/-!
# The operator comparison on the selected subgroup

Keep the given order of the children and use the canonical prime basis
of every operator space. The prime dimension of the first leaf fixes
the common row length.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber

namespace Pencil

section Coordinates

variable {p n m : ℕ} [Fact p.Prime] {C : Type} [AddCommGroup C] [Module (ZMod p) C]
    (b : Basis (Fin n) (ZMod p) C) (V : Submodule (ZMod p) C)

def resize (e : finrank (ZMod p) V = m) : Basis (Fin m) (ZMod p) V :=
  let h : (standardBasis b V).1 = m :=
    (Fintype.card_fin _).symm.trans ((finrank_eq_card_basis (standardBasis b V).2).symm.trans e)
  h ▸ (standardBasis b V).2

theorem resize_rows (e : finrank (ZMod p) V = m) :
    columns (resize b V e) b V.subtype = columns (standardBasis b V).2 b V.subtype := by
  have h : m = (standardBasis b V).1 :=
    e.symm.trans ((finrank_eq_card_basis (standardBasis b V).2).trans (Fintype.card_fin _))
  subst h
  rfl

end Coordinates

section Structure

variable {F C : Type} [Field F] [Ring C] [Algebra F C] [IsSimpleRing C]
    {k : ℕ} (V : Fin k → Submodule (Subalgebra.center F C) C)

local notation "K" => Subalgebra.center F C

scoped instance spaceModule : Module K (K × (∀ j, V j)) := inferInstance

scoped instance spaceTower : IsScalarTower F K (K × (∀ j, V j)) := inferInstance

end Structure

section Build

variable {p k n m : ℕ} [Fact p.Prime] {C G X : Type}
    [Ring C] [Algebra (ZMod p) C] [IsSimpleRing C] [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] (D : Tables.Subset.Domain X) (π : G →* Equiv.Perm X)
    (inj : Function.Injective π) (l : List G) (top : listGroup l = ⊤)
    (b : Basis (Fin n) (ZMod p) C) (V : Fin k → Submodule (Subalgebra.center (ZMod p) C) C)
    (v : ∀ j, Basis (Fin m) (ZMod p) (V j))

local notation "K" => Subalgebra.center (ZMod p) C

def assemble (R : Rule K G (K × (∀ j, V j)) C C) (t : K × (∀ j, V j))
    (ht1 : R.left t = 1) (ht2 : R.right t = 1) (ht3 : ∀ g, R.action.act g t = t) :
    RuleJob where
  p := p
  «K» := K
  k := (scalarBasis b).1
  e := (scalarBasis b).2
  G := G
  X := X
  letters := D
  π := π
  inj := inj
  l := l
  top := top
  D := K × (∀ j, V j)
  n := (scalarBasis b).1 + k * m
  b := blockBasis («K» := K) (V := fun j => V j) (scalarBasis b).2 v
  C := C
  alg := overCenter
  algTower := centerTower
  m := n
  c := b
  P := R
  t := t
  ht1 := ht1
  ht2 := ht2
  ht3 := ht3

end Build

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    {i : (vertex q.P q.R d).Center} {N : Subgroup G} {k : ℕ} (T : Fiber A i N k)
    (l : List N) (fix : N ≤ fieldStab (vertex q.P q.R d).motion i)
    (hl : listGroup l = ⊤) (B : Pencils A (Fintype.card X))

abbrev width := finrank (ZMod p) (B.T A.first)
abbrev head := scalarBasis (q.localBasis d i).2

def row (j : Fin k) : Basis (Fin (width q A B)) (ZMod p) (T.block B j) :=
  resize (q.localBasis d i).2 ((T.block B j).restrictScalars (ZMod p)) (T.uniform B j)

abbrev basis : Basis (Fin ((head q (d := d) (i := i)).1 + k * width q A B)) (ZMod p)
    (T.Space B) :=
  blockBasis (K := Subalgebra.center (ZMod p) (Corner i)) (V := fun j => T.block B j)
    (head q (d := d) (i := i)).2 (row q A T B)

def input (V : Fin k → (Corner i)ˣ) : RuleJob :=
  assemble q.D (q.π.comp N.subtype) (q.inj.comp N.subtype_injective) l hl
    (q.localBasis d i).2 (T.block B) (row q A T B)
    (T.comparison B fix V) (T.point B) (T.point_value B 1) (T.point_value B V)
    (T.point_fixed B fix)

theorem solutions (τ : G) :
    (input q A T l fix hl B (T.targets τ)).job.q.solutions =
      T.goals (.pencil B) τ := by
  rw [RuleJob.solutions]
  exact Set.ext fun g => (T.pencil_iff B fix τ g).symm

end Pencil

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
