module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Conjugation

@[expose] public section

/-!
# Recovering the points of a tracked subgroup and a usable orbit bound
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)
open scoped IsMulCommutative

namespace Visible

variable (q : Jobs.Transport.Query) {S : Subgroup q.A.top.ker} (r : q.A.CoreRows S)

theorem width : q.u ≤ q.N.coords.tests.length := by
  have h : q.u ≤ q.N.dimension := by
    obtain ⟨M,_,he⟩ := q.A.model
    rw [q.N.dimension_eq,← he]
    exact LinearMap.finrank_le_finrank_of_injective M.diagonal_injective
  exact h.trans (GI.FiniteAlgebra.echelon_length _ _)

theorem points_length : r.points.length = r.gens.length := by
  rw [CoreRows.points,List.length_map,List.length_attach]

theorem points_map : r.points.map q.A.top.ker.subtype = r.gens.map q.A.denote := by
  rw [CoreRows.points,List.map_map]
  exact List.attach_map_val

theorem entry (i : Fin r.points.length) :
    q.A.denote (r.gens.get (i.cast (points_length q r))) = (r.points.get i).val := by
  have eq := points_map q r
  have h : i.val < (r.points.map q.A.top.ker.subtype).length := by
    rw [List.length_map]
    exact i.isLt
  have he := List.getElem_of_eq eq h
  simp only [List.getElem_map] at he
  exact he.symm

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

variable (h : Ready Γ x) {E L : ∀ i, Subgroup (x i).A.top.ker}
    (c : ∀ i, (x i).A.CoreRows (E i))
    (hc : Word Γ (fun i => listWord (x i) (c i).gens))

include h in
theorem power (j : ℕ) : Num Γ (fun i => (x i).N.coords.tests.length ^ j) := by
  induction j with
  | zero => exact (Num.const _ 1).congr fun _ => (pow_zero _).symm
  | succ _ ih =>
    exact (ih.mul (Split.Presentation.width h.data)).congr fun _ => (pow_succ _ _).symm

include hc in
theorem count : Num Γ (fun i => (c i).points.length) :=
  (Atom.Probe.count (l := fun i => (c i).gens)
    (f := fun i => cover (x i).N) hc).congr (fun i => (points_length (x i) (c i)).symm)

include h hc in
theorem points :
    One (Γ.bindFin fun i => (c i).points.length) (fun z => Initial.view (x z.1))
      (Y := fun z => (x z.1).A.top.ker) (fun z => motion (x z.1))
      (fun z => (c z.1).points.get z.2) := by
  let n := fun i => (c i).points.length
  let j := fun z : Σ i, Fin (n i) => z.2.cast (points_length (x z.1) (c z.1))
  have hr := Atom.Probe.get (Γ := Γ.bindFin n) (l := fun z => (c z.1).gens)
    (f := fun z => cover (x z.1).N) (hc.liftFin n) (h.data.degree.liftFin n)
    (i := j) (Num.finIndex Γ n)
  exact visible (h.liftFin n) (fun z => (c z.1).points.get z.2)
    (fun z => (c z.1).gens.get (j z)) (fun z => entry (x z.1) (c z.1) z.2) hr

end Visible

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core
