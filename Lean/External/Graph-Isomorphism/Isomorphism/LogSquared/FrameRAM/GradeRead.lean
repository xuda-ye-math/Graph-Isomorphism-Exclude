module

public import Isomorphism.LogSquared.FrameRAM.GradeStage

@[expose] public section

/-! # Compute the entire radical filtration in the actual row problem -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
open BasisRAM
attribute [local instance] slotAlg

attribute [local instance] oppositeRing oppositeGroup oppositeAlg opScalars opModule opTower

variable {b : α → Sheet} {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark}
    {t : ∀ i, (b i).group} {s : ∀ i, List (b i).group}

abbrev coreRing {b : Sheet} (x : b.Mark) : Ring (corner x) :=
  inferInstanceAs (Ring (localRing x))
abbrev coreGroup {b : Sheet} (x : b.Mark) : AddCommGroup (corner x) :=
  (coreRing x).toAddCommGroup
attribute [local instance] coreRing coreGroup

theorem unopRow {b : Sheet} {x : b.Mark} {s : List b.group} (hs : listGroup s = locker x)
    (g : (corner x)ᵐᵒᵖ) :
    vector (opBasis x s hs) g = vector (cornerBasis x s hs).2 g.unop :=
  unop_vector (cornerBasis x s hs).2 g

theorem Problem.moves (h : Problem Γ w x t s) (d : Read Γ b) :
    BlockRun.Operators (fun i => (b i).subChart.tests)
      (fun i => jac (x i) (s i) (h.exact i)) (fun i => @SMul.smul _ _ (opModule (x i)).toSMul) Γ := by
  let a := fun i => opBasis (x i) (s i) (h.exact i)
  let r := fun i => jac (x i) (s i) (h.exact i)
  have H : Shown Γ a := ⟨(h.opposite d).prime,(h.opposite d).size⟩
  have hr := h.radical d
  refine ⟨Elimination.count (cs := fun i => (BasisRAM.axes (a i)).tests) (xs := r) hr,?_⟩
  intro β Δ e inc j hj v hv
  let T := fun z => (r (e z)).get (j z)
  have ht := (H.weaken inc).get (l := fun z => r (e z)) (hr.weaken inc) j hj
  have hs := ((h.map d).weaken inc).apply (fun z => (T z).unop)
    (ht.congr fun z => unopRow (h.exact (e z)) (T z))
  exact (d.pull inc).eval (fun z => (T z).unop.val) hs v hv

theorem Problem.level (h : Problem Γ w x t s) (d : Read Γ b) {j : α → ℕ} (hj : Num Γ j) :
    Word Γ (fun i => matrix (b i).subPrime (stageRows (x i) (s i) (h.exact i) (j i))) :=
  Powers.run (b := fun i => (b i).subPrime)
    ⟨d.data.field.prime,d.k.mul d.data.field.size⟩ (h.moves d) hj

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
