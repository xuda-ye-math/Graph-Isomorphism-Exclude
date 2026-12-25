module

public import GIReduce.LogSquared.Positions.TreeDualStrip

@[expose] public section

/-!
# The joint kernel on the original domains and its local central images
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Function
variable {I H P : Type} [Group H] [Group P] {b : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) b) (f : ∀ i, H →* G i)

variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)

variable {B : I → Type} [∀ i, Group (B i)]
    (v : ∀ i, H →* B i) (u : ∀ i, B i →* G i)
    (hv : ∀ i x, u i (v i x) = f i x)
local notation "N" => MonoidHom.ker (jointRead s f q)

def oldRead := (q.prod (MonoidHom.pi v)).comp (gate s f).ker.subtype

theorem old_iff (x : R) :
    x ∈ (oldRead s f q v).ker ↔ q x.val = 1 ∧ ∀ i, v i x.val = 1 := by
  rw [MonoidHom.mem_ker,Prod.ext_iff,funext_iff]
  rfl

include hv

theorem old_le : (oldRead s f q v).ker ≤ N := by
  intro x hx
  obtain ⟨h,hx'⟩ := (old_iff s f q v x).mp hx
  refine (joint_iff s f q x).mpr ⟨h,fun i => ?_⟩
  have ht : f i x.val = 1 := by rw [← hv,hx',map_one]
  let a := (s i).restricted (f i) (gate s f) (fun z hz => (gate_iff s f z).mp hz i)
  have he : a x = 1 := Subtype.ext ht
  refine ⟨by rw [ht,map_one],?_⟩
  change (s i).p ((s i).read (a x)) = 1
  rw [he,map_one,map_one]

theorem kernel_at (x : R) (hx : x ∈ N) (i : I) :
    ∃ a : center (s i).E, a.val.val = u i (v i x.val) := by
  rw [hv]
  obtain ⟨_,h⟩ := (joint_iff s f q x).mp hx
  exact (s i).vanishes ⟨_,(gate_iff s f x.val).mp x.property i⟩ (h i).1 (h i).2

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

