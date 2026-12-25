module

public import Isomorphism.LogSquared.TerminalRAM.Index
public import GIMachine.Quartic.Solvable.Branch.Representatives

@[expose] public section

/-! # Computing the ordered right-coset transversal -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide.Wire.Payload (Host)
open GI.LogSquared.Wide.VectorEntry.Carrier (atJob pairQuery)
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire.Payload.Motion (Leaf)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Frame.Quartic

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {e : ℕ}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

variable {x : α → Scene e}

open GI.RAM.First.Affine.Chart

set_option exponentiation.threshold 4096 in
theorem Input.representatives (h : Input Γ x) (bound : Num Γ (fun i => (x i).size ^ 12))
    (ok : ∀ i, (x i).reps ≠ []) :
    PermList Γ (fun i => (x i).reps.map (cover (x i).N)) := by
  let K := fun i => listGroup (x i).S.gens
  let f := fun i => cover (x i).N
  have hi : ∀ i, (K i).index ≤ (x i).size ^ 12 := by
    intro i
    rw [← Enumerate.index_eq]
    exact (x i).small.mpr (ok i)
  have hm : Seed.Matches Γ (fun a => cosets (K a)) (fun _ => QuotientGroup.mk 1) f := by
    intro β Δ e port hp u v hu hv
    have hn := h.core.data.degree.pull e port hp
    have test := PermList.member (Word.pull h.lifts e port hp) (hu.mul (hv.inv hn) hn) hn
    apply test.congr
    intro z
    change bit (f (e z) (u z) * (f (e z) (v z))⁻¹ ∈
      listGroup ((x (e z)).S.gens.map (f (e z)))) = _
    rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem
      (x (e z)).N.numberedDomain.faithful]
    exact congrArg bit (propext (cosets_iff _ _ _).symm)
  exact Solvable.Selection.tails_word K f (fun a => (x a).N.gens)
    (fun a => Sift.fastMember (x a).N.π (x a).N.points (x a).S.gens)
    (fun a => Sift.fastMember_correct (x a).N.π (x a).N.faithful (x a).N.points
      (x a).N.full (x a).S.gens) h.core.data.degree bound h.core.data.columns.gens hi hm

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd
end
