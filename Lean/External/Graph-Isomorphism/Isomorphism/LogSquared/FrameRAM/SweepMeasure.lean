module

public import Isomorphism.LogSquared.FrameRAM.SweepChoices
public import Isomorphism.LogSquared.FrameRAM.PivotSize

@[expose] public section

/-! # Read the running coset before recording the dimensions for its batch -/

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
open Support GI.LogSquared.Positions
namespace Filters

variable {v : Node} {s : List v.v.P.I} {k : ℕ} (g : v.Filters s k)


def reported (j : Fin (words s.length k).length) : List ℕ :=
  match sweep (screens g) j.val with
  | none => []
  | some c => (g j c).children

theorem stopped (n m : ℕ) (h : n ≤ m) (e : sweep (screens g) n = none) :
    sweep (screens g) m = none := by
  induction h with
  | refl => exact e
  | step _ ih =>
    rw [sweep]
    split <;> rw [ih]
    rfl

theorem quiet (j : Fin (words s.length k).length) {n : ℕ} (h : n ≤ j.val)
    (e : sweep (screens g) n = none) : reported g j = [] := by
  rw [reported,stopped g _ _ h e]

theorem report_bound (j : Fin (words s.length k).length) :
    ∀ n ∈ reported g j, n ≤ v.v.d := by
  unfold reported
  split
  · exact fun _ h => (List.not_mem_nil h).elim
  · exact FilterRun.bounded _

theorem report_charge (c₀ : ℕ) (j : Fin (words s.length k).length) :
    ((reported g j).map fun n => mass n c₀ (fun i => 2*v.v.P.w i)
      (Finset.univ \ v.batch s k j)).sum ≤
      2^Sheet.rowBits v.z * (5 * mass v.v.d c₀ (fun i => 2*v.v.P.w i) Finset.univ) := by
  unfold reported
  split
  · exact Nat.zero_le _
  next c _ => exact (g j c).charge c₀

def tickets (j : Fin (words s.length k).length) :=
  (reported g j).map (Prod.mk (v.batch s k j))

def children := (List.finRange (words s.length k).length).flatMap (tickets g)

theorem descent (hd : s.Nodup) (full : ∀ i, i ∈ s) (large : v.z.M < v.v.active)
    (u : Finset v.v.P.I × ℕ) (hu : u ∈ children g) :
    u.2 ≤ v.v.d ∧ FrameTree.depth v.v.P.u (Finset.univ \ u.1) v.z.M < v.v.P.rank ∧
      ∑ i ∈ u.1, v.v.P.u i ≤ v.z.M + k*v.z.a := by
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
  have h := v.batch_bounds s k j hd full large
  exact ⟨report_bound g j n hn,
    FrameTree.drop _ _ _ v.z.pos (Finset.subset_univ _) h.1,h.2⟩

end Filters

end Node

end GI.LogSquared.FrameRAM
end
