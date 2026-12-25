module

public import GIReduce.LogSquared.Positions.TreeDualBridgeDefect

@[expose] public section

/-! # Inflation keeps the passive coordinate unchanged -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Function Subgroup
open scoped _root_.Classical
open GI.LogSquared.Models
variable {I P : Type} [Group P] [Fintype I] [DecidableEq I]
    {T : I → Type} [∀ i, Group (T i)] {p r : ℕ} (d : ∀ i, Piece (T i) p r)
    (v : ∀ i, T i → (d i).tag.pair.position)
    (hv : ∀ i x, (d i).tag.pair.simple (v i x) = x)
    (sites : CoverTable I) (labels : ∀ i, CoverTable (d i).tag.pair.position)

variable (P)

def jointDefects := (residuals d v sites labels).map
  (MonoidHom.inr P (∀ i, (d i).tag.pair.position))

include hv in
theorem jointDefects_eq :
    listGroup (jointDefects P d v sites labels) = (inflate d P).ker := by
  rw [jointDefects,listGroup_map,residuals_eq d v hv]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨z,hz,e⟩
    change (1,z) = (x,y) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact MonoidHom.mem_ker.mpr (Prod.ext rfl (MonoidHom.mem_ker.mp hz))
  · intro h
    have e := MonoidHom.mem_ker.mp h
    exact ⟨y,MonoidHom.mem_ker.mpr (congrArg Prod.snd e),Prod.ext (congrArg Prod.fst e).symm rfl⟩

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
