module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Quotient
public import GIReduce.Auxiliary.Common.Preimage

@[expose] public section

/-!
# Linear preimages and intersections on prime coordinates

For each source row, reduce its image modulo the target span.
Eliminate the residual coordinate tests while retaining the full
source rows, which may be redundant.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Common

namespace Map

variable {α : Type} {Γ : Formula.Context α}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (W i)}
    {T : ∀ i, V i →ₗ[ZMod (p i)] W i} (h : Map Γ b c T)

theorem identity (s : Shown Γ b) :
    Map Γ b b (fun _ => LinearMap.id) := by
  refine ⟨s,s,s.basis.congr ?_⟩
  intro i
  rw [columns,show ⇑(LinearMap.id : V i →ₗ[ZMod (p i)] V i) = id from rfl,List.map_id]

include h

variable (r : ∀ i, List (W i)) (hr : Word Γ (fun i => matrix (c i) (r i)))
include hr

theorem slice (l : ∀ i, List (V i)) (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Word Γ (fun i => matrix (b i) (Fiber.slice (axes (c i)) (T i) (r i) (l i))) := by
  let d := fun i => (l i).length
  let rem := fun i => (reduceRows (r i) (axes (c i)).tests).comp (T i)
  let cs := fun i => (axes (c i)).tests.map (fun t => t.comp (rem i))
  have len : Num Γ (fun i => (cs i).length) :=
    h.target.width.congr fun _ => (List.length_map _).symm
  have im := (h.liftFin d).apply (fun z => (l z.1).get z.2) (h.source.entries hl)
  have raw := Elimination.reduceRows (Γ := Γ.bindFin d) (V := fun z => W z.1)
    (p := fun z => p z.1) (fun z => (axes (c z.1)).tests) (fun z => r z.1)
    (fun z => T z.1 ((l z.1).get z.2)) (h.target.prime.liftFin d)
    (h.target.width.liftFin d) (hr.liftFin d) im
  have reduced := list_map (b := c) (l := l) (f := fun i => rem i) (Elimination.count hl) raw
  have ht : Word Γ (fun i => Elimination.rows (cs i) (l i)) := by
    apply reduced.congr
    intro i
    rw [matrix,Elimination.rows,Elimination.rows,List.map_map]
    apply congrArg (Codec.nat.list.list.put)
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,Elimination.values,cs,List.map_map]
    rfl
  apply (Elimination.kernel_with cs (fun i => (axes (b i)).tests)
    l h.source.prime len h.source.width ht hl).congr
  intro i
  simp only [Elimination.tests,cs,List.map_map]
  rfl

theorem fiber : Word Γ (fun i => matrix (b i)
    (Fiber.rows (axes (b i)) (axes (c i)) (T i) (r i))) :=
  h.slice r hr (fun i => (axes (b i)).gens) h.source.basis

end Map

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
