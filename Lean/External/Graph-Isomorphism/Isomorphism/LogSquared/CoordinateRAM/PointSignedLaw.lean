module

public import Isomorphism.LogSquared.CoordinateRAM.PointLawRead

@[expose] public section

/-! # Evaluate the signed chart multiplication through ordered lifts -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Source GI.RAM.First.Affine.Chart
open scoped _root_.Classical

namespace Support
variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))

open GI.Vector.Affine PointBoard
variable (J : ∀ i, Subgroup (Perm (n i))) (s : ∀ i, List (Perm (n i)))
    (hs : ∀ i, listGroup (s i) = J i)
    (hn : Num Γ n) (seen : Visible Γ B)

include hn seen in
theorem supportLaw (p : PermList Γ (fun i =>
    (lifts (B i) (J i) (s i) (hs i)).map (Atoms.stabilizer (B i) (J i)).subtype))
    {j k m : α → ℕ} (hj : Num Γ j) (hk : Num Γ k) (hm : Num Γ m) :
    Num Γ (fun i => bit (law (Atoms.localList (B i) (J i) (s i) (hs i)) (j i) (k i) (m i))) := by
  let l := fun i => lifts (B i) (J i) (s i) (hs i)
  let f := fun i => (Atoms.stabilizer (B i) (J i)).subtype
  have t := fun {r : α → ℕ} (hr : Num Γ r) => padded (l := l) f p hn hr
  have u := agreement B hn seen J Γ id id (fun _ _ => rfl)
    (fun i => (l i)[j i]?.getD 1 * (l i)[k i]?.getD 1)
    (fun i => (l i)[m i]?.getD 1) ((t hj).mul (t hk) hn) (t hm)
  apply u.congr
  intro i
  apply congrArg bit
  apply propext
  rw [translated,map_mul,law,← images,mapped_default,mapped_default,mapped_default]
  rfl

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
