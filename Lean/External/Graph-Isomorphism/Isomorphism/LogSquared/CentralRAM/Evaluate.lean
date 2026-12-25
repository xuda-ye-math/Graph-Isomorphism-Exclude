module

public import Isomorphism.LogSquared.CentralRAM.Layer
public import Isomorphism.LogSquared.AffineRAM.Linear
public import GIMachine.Quartic.Affine.Principal.Scalar

@[expose] public section

/-! # Equality on the original linear image and on the adjoint image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

theorem same (g y : N.G) :
    imageWord N g⁻¹ = imageWord N y⁻¹ ↔
    N.action.left.rangeRestrict g = N.action.left.rangeRestrict y := by
  rw [image_iff]
  exact ⟨fun h => Subtype.ext (LinearEquiv.ext fun t => LinearMap.congr_fun h t),
    fun h => LinearMap.ext fun t => DFunLike.congr_fun (congrArg Subtype.val h) t⟩

theorem central {J : Subgroup N.G} (g y : J) :
    g.val * y.val⁻¹ ∈ N.Scalars ↔
    (SmallImage.regular (N.action.projected J)).act 1 g =
      (SmallImage.regular (N.action.projected J)).act 1 y := by
  change N.action.adjoint.left (g.val * y.val⁻¹) = 1 ↔
    1 * (N.action.projected J).rangeRestrict g = 1 * (N.action.projected J).rangeRestrict y
  rw [one_mul,one_mul,map_mul,map_inv,mul_inv_eq_one]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))

include h v

theorem test (g t : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (ht : Scan.Table Γ (fun i => u i (t i))) :
    Num Γ (fun i => bit ((M i).action.left.rangeRestrict (g i) =
      (M i).action.left.rangeRestrict (t i))) := by
  have read (a : ∀ i, (M i).G) (ha : Scan.Table Γ (fun i => u i (a i))) :=
    (h.evaluate (fun i => (v i).faithful) (fun i => (a i)⁻¹)
      (Word.congr (ha.inv h.degree) (fun i => by simp only [map_inv]))).1
  exact (equal_num (read g hg) (read t ht)).congr fun i =>
    congrArg bit (propext (same (N := M i) _ _))

theorem compare (J : ∀ i, Subgroup (M i).G) :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => SmallImage.regular ((M i).action.projected (J i)))
      (fun _ => 1) (fun i => (u i).comp (J i).subtype) := by
  intro β Δ e r hr g t hg ht
  have a := h.pull (Δ := Δ) e r hr
  have b := hg.mul (ht.inv a.degree) a.degree
  apply (central_num evaluates a (fun i => (v (e i)).faithful)
    (fun i => (g i).val * (t i).val⁻¹) (Word.congr b (fun i => by
      simp only [map_mul,map_inv,MonoidHom.comp_apply,Subgroup.subtype_apply]))).congr
  exact fun i => congrArg bit (propext (central (N := M (e i)) (g i) (t i)))

end GI.LogSquared.CentralRAM
end
