module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationBand
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationCompute
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryLoop

@[expose] public section

/-! # Solve a full affine equation by a bounded descent through fixed spaces -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
namespace Read
variable (h : Read Γ d)
include h

theorem band {j : α → ℕ} (hj : Num Γ j)
    (c : ∀ i, GeneratorCoset (s i).G) (hr : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (v : Primary.Shown Γ (fun i => (s i).tail (c i))) :
    Split Γ (fun i => (d i).band (j i) (c i)) := by
  have t := h.layer hj
  exact ⟨t.up.tail c hr v,t.projection.pushRows _ (h.level (hj.add (Num.const Γ 1)))⟩

theorem step (k : Endpoints Γ w) {j : α → ℕ} (hj : Num Γ j)
    (q : Answer Γ s (fun i => ((d i).layer (j i+1)).up.fibre)) :
    Answer Γ s (fun i => ((d i).layer (j i)).up.fibre) := by
  apply q.bind h.source
  rotate_left
  · intro β Δ e inc c hc hr v
    have z := (h.pull inc).band (hj.weaken inc) c hr v
    have a := z.inside (fun i => (d (e i)).band_contains (j (e i)) (c i) (hc i))
    refine (a.silentAnswer (k.pull inc)
      (fun i => (d (e i)).band_silent (j (e i)) (c i) (hc i))).change ?_
    intro i
    exact (Slice.same _ _).trans (tail_eq _ _)
  intro i g hg
  exact (((d i).layer (j i+1)).up_iff g).mpr ((d i).nested (j i)
    ((((d i).layer (j i)).up_iff g).mp hg))

theorem solve (k : Endpoints Γ w) (hp : ∀ i, IsPGroup (w i).p (s i).f.ker) :
    Answer Γ s (fun i => (d i).fibre) := by
  let A := fun i j => ((d i).layer ((d i).n-j)).up.fibre
  have init (i : α) : A i 0 = Set.univ := (d i).begin_eq (hp i)
  refine (h.source.loop h.base.size A init ?_).change (fun i => ?_)
  · intro β Δ e inc j hj r
    let m := fun i => (d (e i)).n - ((j i).val+1)
    apply (h.pull inc).step (k.pull inc) (j := m)
      ((h.base.size.weaken inc).sub (hj.add (Num.const Δ 1)))
    apply r.change
    intro i
    have z : (d (e i)).n - (j i).val = m i + 1 := by
      unfold m
      have t : (j i).val < (d (e i)).n := (j i).isLt
      omega
    dsimp only [A]
    rw [z]
  dsimp only [A]
  rw [Nat.sub_self,final_eq]

end Read
end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
