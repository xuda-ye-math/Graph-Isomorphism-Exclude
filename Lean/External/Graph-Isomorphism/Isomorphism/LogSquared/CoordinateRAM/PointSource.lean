module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatch

@[expose] public section

/-! # Lift a visible generator number to the original action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

variable (v : Branch) {m : ℕ} (u : v.z.N.G →* Perm m)

def images := v.inside.map (fun g => u g.val.val)

theorem image_count : v.board.s.length = (v.images u).length := by
  dsimp only [images]
  with_reducible_and_instances exact v.length_eq.trans (List.length_map _).symm

theorem image_at (j : Fin v.board.s.length) :
    (v.images u).get (j.cast (v.image_count u)) = u (v.source j) := by
  dsimp only [images,source,generator]
  with_reducible_and_instances exact lookup v.inside (fun g => u g.val.val) v.length_eq j

theorem table {m : α → ℕ} (f : ∀ i, (b i).z.N.G →* Perm (m i))
    (hm : Num Γ m) (hs : PermList Γ (fun i => (b i).images (f i)))
    (j : ∀ i, Fin (b i).board.s.length) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => f i ((b i).source (j i))) := by
  let k := fun i => (j i).cast ((b i).image_count (f i))
  have hk : Num Γ (fun i => (k i).val) := by
    simpa only [k,Fin.val_cast] using hj
  apply Word.congr (hs.get hm (i := k) hk)
  intro i
  exact congrArg (Codec.permutation _).put ((b i).image_at (f i) (j i))

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
