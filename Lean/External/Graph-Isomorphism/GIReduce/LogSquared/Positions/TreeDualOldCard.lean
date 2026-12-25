module

public import GIReduce.LogSquared.Positions.TreeDualOldCenter

@[expose] public section

/-!
# Count the remaining central kernel only once per old position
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
theorem preimage_count {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y]
    (f : X →* Y) (E : Subgroup Y) :
    Nat.card (((center E).map E.subtype).comap f) ≤ Nat.card f.ker * Nat.card (center E) := by
  let Z := (center E).map E.subtype
  have hk : f.ker ≤ Z.comap f := fun x hx => show f x ∈ Z by
    rw [MonoidHom.mem_ker.mp hx]; exact Z.one_mem
  have hm : (Z.comap f).map f ≤ Z := map_comap_le _ _
  have hc := f.ker.relIndex_mul_card (Z.comap f)
  rw [inf_eq_left.mpr hk,relIndex_ker,mul_comm] at hc
  exact hc.ge.trans (Nat.mul_le_mul_left _ ((card_le_of_le hm).trans
    (Nat.card_le_card_of_surjective _ (E.subtype.subgroupMap_surjective _))))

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

include hv in
theorem old_count [Fintype I] [∀ i, Finite (G i)] [∀ i, Finite (B i)] :
    Nat.card ((N).map (QuotientGroup.mk' (oldRead s f q v).ker)) ≤
      ∏ i, Nat.card (u i).ker * Nat.card (center (s i).E) := by
  let m := oldRead s f q v
  let Z (i : I) := ((center (s i).E).map (s i).E.subtype).comap (u i)
  have h (a : (N).map m) (i : I) : a.val.2 i ∈ Z i := by
    obtain ⟨_,x,hx,rfl⟩ := a
    obtain ⟨z,hz⟩ := kernel_at s f q v u hv x hx i
    exact ⟨z.val,z.property,hz⟩
  let j (a : (N).map m) (i : I) : Z i := ⟨a.val.2 i,h a i⟩
  have he (a : (N).map m) : a.val.1 = 1 := by
    obtain ⟨_,x,hx,rfl⟩ := a
    exact ((joint_iff s f q x).mp hx).1
  have hi : Injective j := fun a b hab => Subtype.ext (Prod.ext ((he a).trans (he b).symm)
    (funext fun i => congrArg Subtype.val (congrFun hab i)))
  have ht := Nat.card_le_card_of_injective j hi
  rw [Nat.card_pi] at ht
  rw [← relIndex_ker,QuotientGroup.ker_mk',relIndex_ker]
  exact ht.trans (Finset.prod_le_prod (fun i _ => preimage_count (u i) (s i).E))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

