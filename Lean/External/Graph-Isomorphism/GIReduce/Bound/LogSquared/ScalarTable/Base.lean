module

public import GIReduce.Bound.LogSquared.ScalarTable.Restore

@[expose] public section

/-!
# Reading the short action on the encoded cover

The permutation action is evaluated on a lift in the original group.
Its kernel is the enlarged denominator at the first cyclic stage.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.Faithful GI.Tables GI.Vector.Homogeneous.Terminal
open GI.LogSquared.Wide.Change
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} (H : Hint d R μ)
    {t : Tables.Input G} (a : t.Assignment) (hp : 1 ≤ t.rows) (hd : t.rows ≤ d)

variable (f : L →* Perm n) (hf : listGroup (H.lifts.map μ) = f.ker)

def coordinates : H.top.cover.group →* Perm n := Hint.read R (f.comp μ)

include hf in
theorem coordinates_exact :
    (coordinates H f).ker = (H.top.powerCover 1).denominator := by
  have ht : H.top.subgroup = (f.ker.map H.decode.symm.toMonoidHom) :=
    H.subgroup.trans (congrArg (Subgroup.map H.decode.symm.toMonoidHom) hf)
  change _ = (Powers.group H.top.subgroup 1).comap H.cover.project
  rw [Powers.one,ht]
  ext x
  obtain ⟨g,rfl⟩ := R.equiv.surjective x
  change Hint.read R (f.comp μ) (R.equiv g) = 1 ↔
    H.cover.project (R.equiv g) ∈ f.ker.map H.decode.symm.toMonoidHom
  rw [Hint.read_encode,H.project_eq]
  exact ⟨fun h => ⟨μ g,h,rfl⟩,
    fun ⟨y,hy,e⟩ => (congrArg f (show y = μ g from H.decode.symm.injective e).symm).trans hy⟩

end GI.LogSquared.ScalarTable
