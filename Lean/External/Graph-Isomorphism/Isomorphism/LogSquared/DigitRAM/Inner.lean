module

public import Isomorphism.LogSquared.DigitRAM.MatrixPlay

@[expose] public section

/-! # The diagonal instance of the matrix solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}

open GI.LogSquared.Wide.Change GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (outer)
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
open GI.RAM.First.Quartic.LabelScheme
open GI.Quartic.Large.Linear


namespace Site
variable (s : Site j r) (w : Tables.Input s.u.M.G) (hw : w.rows ≤ s.k)

def inner (hw : w.rows ≤ s.k) : MatrixJob j r :=
  ⟨s,s.u.M.G,s.u.m,s.R,w.grid,hw,Tables.diagonal w.action⟩

theorem valid (v : GI.Vector.Homogeneous.Terminal.Visible (ScalarTable.joint s.A) w) :
    (s.inner w hw).Valid := by
  refine ⟨w.compatible.ternary,?_⟩
  change ∀ (i j : Fin w.rows) (g h : s.u.M.G), ScalarTable.joint s.A g = ScalarTable.joint s.A h →
    g ∈ Tables.entries w.cell i j → h ∈ Tables.entries w.cell i j
  intro i j g h he hg
  cases hc : w.cell i j with
  | none =>
    rw [Tables.entries,hc] at hg
    exact hg.elim
  | some b =>
    rw [Tables.entries,hc] at hg ⊢
    have hk : h * g⁻¹ ∈ (ScalarTable.joint s.A).ker := by
      change ScalarTable.joint s.A g = ScalarTable.joint s.A h at he
      rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    have hl := (listGroup b.generators).mul_mem (v.stable _ _ _ hc hk)
      (show g * b.rep⁻¹ ∈ listGroup b.generators from hg)
    rw [← mul_assoc,inv_mul_cancel_right] at hl
    exact hl

theorem target : (s.inner w hw).target = w.solutions := by
  apply Set.ext
  intro (g : s.u.M.G)
  change (∀ i, g ∈ Tables.entries w.cell i ((w.action.toPerm g)⁻¹ i)) ↔ _
  simp only [w.action.inv_toPerm_apply]
  rfl

theorem good (v : GI.Vector.Homogeneous.Terminal.Visible (ScalarTable.joint s.A) w)
    (K : Cyclic.Block) : w.Good (Fintype.card s.u.P) ((s.inner w hw).answer K) := by
  rw [s.u.view.size]
  exact ⟨((s.inner w hw).correct K (s.valid w hw v)).trans (s.target w hw),
    (s.inner w hw).short K⟩

end Site

end GI.LogSquared.DigitRAM.Fiber
end
