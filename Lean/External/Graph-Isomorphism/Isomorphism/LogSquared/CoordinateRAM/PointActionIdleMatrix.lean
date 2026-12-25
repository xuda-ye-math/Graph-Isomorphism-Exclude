module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGridSources

@[expose] public section

/-! # Read the local matrix of a fixed line from the action on sections -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Vector.Coordinates Module
namespace TensorEntry
variable {F I H : Type} [Field F] [Group H] {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) {n : I → ℕ} (B : ∀ i, Basis (Fin (n i)) F (W i))


theorem read_same {x y : I} (he : y = x) (s : Fin (n y))
    (v : ∀ i, W i) (hv : v y = B y s) :
    v x = B x (Fin.cast (congrArg n he) s) := by
  subst y
  exact hv

theorem eval_fixed (g : H) (x : I) (he : M.π g x = x)
    (T : W x → W x) (h : ∀ v, M.move g v x = T (v x))
    (r : Fin (n x)) (s : Fin (n (M.π g x))) :
    M.localMatrix B g x r s =
      (B x).repr (T (B x (Fin.cast (congrArg n he) s))) r := by
  classical
  let v := Function.update (fun i => (0 : W i)) (M.π g x) (B _ s)
  have hv : v (M.π g x) = B _ s := Function.update_self ..
  change (B x).repr (M.lift g x (B _ s)) r = _
  rw [← hv,show M.lift g x (v (M.π g x)) = T (v x) from h v,read_same B he s v hv]

theorem eval_line (g : H) (x : I) (he : M.π g x = x)
    (h : ∀ v, M.move g v x = v x) (hw : n x = 1)
    (r : Fin (n x)) (s : Fin (n (M.π g x))) :
    M.localMatrix B g x r s = 1 := by
  rw [eval_fixed M B g x he id h]
  have e : Fin.cast (congrArg n he) s = r := by
    exact (finCongr hw).injective (Subsingleton.elim _ _)
  simp [e]

end TensorEntry
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
