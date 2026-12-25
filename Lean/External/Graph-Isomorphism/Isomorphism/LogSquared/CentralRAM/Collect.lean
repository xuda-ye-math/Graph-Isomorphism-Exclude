module

public import Isomorphism.LogSquared.CentralRAM.Space

@[expose] public section

/-! # A program for the exact compact centralizer exit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Position
variable (main : GI.CFSG) (r : ℕ) {u : Leaf j} (z : Position u)
variable {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} {q : ∀ i, Position (v i)} (h : ScanInput Γ v)

include h

theorem initial : Word Γ (fun i => (first (v i)).state) := by
  apply Word.congr (h.data.perms.compressed h.data.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (v i).M.domain (v i).u (v i).view.faithful _).symm

theorem forward : Chain.Forward Γ
    (fun i k => ((first (v i)).path main r k).state) (fun i => Image.capacity (v i).m) := by
  refine ⟨initial h,capacity h,fun i k =>
    Principal.endpoint_bound (v i).M (v i).u (v i).view _,?_⟩
  intro β Δ f inc k hw
  apply (progress main r (q := fun i => (first (v (f i))).path main r (k i))
    (ScanInput.change h f inc.port inc.value) hw).congr
  intro i
  rw [path_succ]

theorem collect : Word Γ (fun i => (first (v i)).answer main r) := by
  apply Chain.unwind (t := fun i k => ((first (v i)).path main r k).answer main r)
    (forward main r h) (Cap.fixed_power h.data.dimension 2) _ (size h)
    (fun i k => fitsAnswer main r _)
  · intro β Δ f inc k hv ht
    refine backward main r (q := fun i => (first (v (f i))).path main r (k i))
      (ScanInput.change h f inc.port inc.value) hv ?_
    apply ht.congr
    intro i
    rw [path_succ]
  · intro hv
    exact finish main r h hv (fun i => terminal main r (first (v i)) _ le_rfl)

end Position

end GI.LogSquared.CentralRAM
end
