module

public import GIReduce.Vector.Affine.Entries.Letters
public import GIReduce.Algebra.Finite.Cost.Action.Column
public import GITheory.Algebra.Finite.Projective
public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# Descending the homogeneous module to natural letters

The computed section of the alternating projection need not preserve
products. The quotient action is well-defined because equality of
affine maps implies equality of their homogenizations on all columns.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

open Module

variable (w i)

def columns : LinearRight (ZMod p) (w.labels.stabilizer i) (w.system.Component i × ZMod p) :=
  (w.system.localLinear i).homogenize (w.system.localOffset i) (w.system.local_cocycle i x.cocycle)

theorem same_columns (C : w.Chart i) {g h : w.labels.stabilizer i} (he : C.map g = C.map h)
    (v : w.system.Component i × ZMod p) :
    (w.columns i).act g v = (w.columns i).act h v := by
  have ha (u : w.system.Component i) :
      (w.system.localLinear i).act g u + w.system.localOffset i g =
        (w.system.localLinear i).act h u + w.system.localOffset i h := C.same u he
  have ho := ha 0
  rw [map_zero,map_zero,zero_add,zero_add] at ho
  have hv := ha v.1
  rw [ho,add_left_inj] at hv
  change ((w.system.localLinear i).act g v.1 + v.2 • w.system.localOffset i g,v.2) =
    ((w.system.localLinear i).act h v.1 + v.2 • w.system.localOffset i h,v.2)
  rw [ho,hv]

def columnRows := echelon (w.localCoords i).gens (w.localCoords i).tests

theorem columnRows_correct : rowSpan (ZMod p) (w.columnRows i) = ⊤ ∧
    LinearIndependent (ZMod p) (w.columnRows i).get := by
  let c := w.localCoords i
  exact (echelon_correct c.gens c.tests (fun v _ => c.separates v)).imp_left
    (fun h => h.trans c.spans)

theorem columnRows_bound : (w.columnRows i).length ≤ N.width := by
  apply (echelon_length _ _).trans
  rw [(w.local_lengths i).2]
  exact le_max_right _ _

noncomputable def columnBasis :=
  ActionProgram.augmented (Basis.mk (w.columnRows_correct i).2
    ((rowSpan_range _).symm.trans (w.columnRows_correct i).1).ge)

def graphRows (v : w.system.Component i) : Fin 1 → List (w.system.Component i × ZMod p) :=
  fun _ => [(v,1)]

theorem graphRows_span (v : w.system.Component i) (r : Fin 1) :
    rowSpan (ZMod p) (w.graphRows i v r) = LinearRight.graphLine (ZMod p) v := by
  simp [rowSpan,graphRows,LinearRight.graphLine]

namespace Natural

variable {w i} (t : w.Natural i) (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def evenAction : ProjectiveRight (ZMod p) (Alt t.n) (w.system.Component i × ZMod p) where
  act g := (w.columns i).equiv (t.liftEven hs hn g)
  act_mul g h := by
    refine ⟨1,fun v => ?_⟩
    rw [Units.val_one,one_smul]
    change (w.columns i).act _ _ = (w.columns i).act _ ((w.columns i).act _ _)
    rw [← (w.columns i).act_mul]
    exact w.same_columns i (t.chart hs hn) (by rw [map_mul,t.even_image,t.even_image,t.even_image]; rfl) _

theorem even_iff (v u : w.system.Component i) (g : Alt t.n) :
    (∀ r, (t.evenAction hs hn).subspaces.act (rowSpan (ZMod p) (w.graphRows i v r)) g =
      rowSpan (ZMod p) (w.graphRows i u r)) ↔
      (w.localAction i).act v (t.liftEven hs hn g) = u := by
  simp only [graphRows_span,forall_const]
  exact (w.system.localLinear i).homogenize_iff _ (w.system.local_cocycle i x.cocycle)
    v u (t.liftEven hs hn g)

end Natural
end GI.Vector.Affine.Job.Seed
