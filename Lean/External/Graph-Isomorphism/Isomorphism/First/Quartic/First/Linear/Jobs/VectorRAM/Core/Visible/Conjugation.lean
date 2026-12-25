module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Many
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Roots

@[expose] public section

/-!
# Comparing conjugates using the displayed linear action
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

variable (q : Jobs.Transport.Query) (z : q.A.top.ker) (a : q.N.G)

abbrev conjugate (g : q.N.G) := g⁻¹ * a * g

abbrev motion := byConjugation q.A.denote q.A.top.ker

theorem project (eq : q.A.denote a = z.val) (g : q.N.G) :
    q.A.denote (conjugate q a g) = ((motion q).act z g).val := by
  change _ = (MulAut.conjNormal (q.A.denote g)⁻¹ z).val
  rw [conjugate,map_mul,map_mul,map_inv,eq,MulAut.conjNormal_apply,inv_inv]

theorem same (eq : q.A.denote a = z.val) (g u : q.N.G) :
    q.N.action.act (conjugate q a g * (conjugate q a u)⁻¹) = 1 ↔
      (motion q).act z g = (motion q).act z u := by
  let b := conjugate q a g * (conjugate q a u)⁻¹
  have hb : q.A.denote b = ((motion q).act z g * ((motion q).act z u)⁻¹).val := by
    rw [show b = conjugate q a g * (conjugate q a u)⁻¹ from rfl,
      map_mul,map_inv,project q z a eq,project q z a eq]
    rfl
  have ht : b ∈ q.A.output.ker := by
    rw [MonoidHom.mem_ker,q.A.reads,hb]
    exact MonoidHom.mem_ker.mp ((motion q).act z g * ((motion q).act z u)⁻¹).property
  have hn : b ∈ q.A.denote.ker ↔ (motion q).act z g = (motion q).act z u := by
    rw [MonoidHom.mem_ker,hb,← Subgroup.coe_one,Subtype.val_inj,mul_inv_eq_one]
  rw [← hn,q.A.joint_kernel,Subgroup.mem_inf,and_iff_right ht,MonoidHom.mem_ker]
  exact ⟨fun h => (q.N.action.left_eq_one b).mpr (fun v => DFunLike.congr_fun h v),
    fun h => LinearMap.ext ((q.N.action.left_eq_one b).mp h)⟩

theorem difference (g u : q.N.G) :
    cover q.N (conjugate q a g * (conjugate q a u)⁻¹) =
      ((cover q.N g)⁻¹ * cover q.N a * cover q.N g) *
        ((cover q.N u)⁻¹ * cover q.N a * cover q.N u)⁻¹ := by
  simp only [conjugate,map_mul,map_inv]

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

theorem visible (h : Ready Γ x) (point : ∀ i, (x i).A.top.ker) (lift : ∀ i, (x i).N.G)
    (eq : ∀ i, (x i).A.denote (lift i) = (point i).val)
    (ha : Scan.Table Γ (fun i => cover (x i).N (lift i))) :
    One Γ (fun i => Initial.view (x i)) (Y := fun i => (x i).A.top.ker)
      (fun i => motion (x i)) point := by
  refine ⟨h.data.degree,?_⟩
  intro β Δ e r he g t hg ht
  have k := h.pull (Δ := Δ) e r he
  have d := k.data.degree
  have w : Scan.Table Δ (fun j => cover (x (e j)).N (lift (e j))) := Word.pull ha e r he
  have l := ((hg.inv d).mul w d).mul hg d
  have b := ((ht.inv d).mul w d).mul ht d
  let f := fun j => conjugate (x (e j)) (lift (e j)) (g j) *
    (conjugate (x (e j)) (lift (e j)) (t j))⁻¹
  have hf : Scan.Table Δ (fun j => cover (x (e j)).N (f j)) := by
    apply Word.congr (l.mul (b.inv d) d)
    intro j
    exact congrArg (Codec.permutation (x (e j)).n).put
      (difference (x (e j)) (lift (e j)) (g j) (t j)).symm
  apply (Initial.tested k f hf).congr
  intro j
  exact congrArg bit (propext (same (x (e j)) (point (e j)) (lift (e j)) (eq (e j)) (g j) (t j)))

end Visible

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core
