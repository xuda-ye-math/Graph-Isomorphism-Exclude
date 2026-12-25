module

public import Isomorphism.LogSquared.FrameRAM.BatchAlign
public import GIReduce.LogSquared.Positions.TreePieces

@[expose] public section

/-! # Merge all successful translates of the corrected kernel into the alignment coset -/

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
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

open GI.LogSquared.Wide.Wire.CoordinatePlay
variable (v : Node) (s r : List v.H)

abbrev orbitRows (x : v.V) := v.v.q.task.spanRows v.B.space s x

abbrev alignUnit (g : v.H) := v.adjust (v.orbitRows s v.left) (v.orbitRows s v.right) g

def offer (g : v.H) : v.Answer :=
  (v.alignUnit s g).map fun _ => ⟨s,g⟩

def matchRows := GeneratorCoset.merge (r.map (v.offer s))

abbrev alignSet (K : Subgroup v.H) := Batch.fiber v.v.q.task
  (v.v.q.task.orbitSpan K v.left) (v.v.q.task.orbitSpan K v.right)

variable (K : Subgroup v.H) (hs : listGroup s = K)

include hs in
theorem align_iff (g : v.H) : (v.alignUnit s g).isSome ↔ g ∈ v.alignSet K := by
  unfold alignUnit adjust
  rw [GI.Position.Batches.Context.primeCorrection_iff]
  unfold orbitRows
  rw [(v.v.q.task.spanRows_correct v.B.space s v.left hs).2.2,
    (v.v.q.task.spanRows_correct v.B.space s v.right hs).2.2]
  rfl

include hs in
theorem match_exact (hr : Covers K r) : answers (v.matchRows s r) = v.alignSet K := by
  let p := fun g => (v.alignUnit s g).isSome
  have he := Batch.pieces_exact v.v.q.task _ _ K s r p
    (Batch.included v.v.q.task K v.left) hs hr (v.align_iff s K hs)
  apply Prefix.union_map r (v.offer s) _ (Batch.fiber_closed _ _ _)
  intro g
  rw [← he,Set.mem_iUnion₂]
  constructor
  · rintro ⟨u,hu,hg⟩
    unfold offer at hg
    cases e : v.alignUnit s u with
    | none => rw [e] at hg; exact False.elim hg
    | some w =>
      rw [e] at hg
      exact ⟨⟨s,u⟩,List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp [p,e]⟩,rfl⟩,hg⟩
  rintro ⟨z,hz,hg⟩
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hu,hp⟩ := List.mem_filter.mp h
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp hp
  exact ⟨u,hu,by rw [offer,e];exact hg⟩

end Node

end GI.LogSquared.FrameRAM
end
