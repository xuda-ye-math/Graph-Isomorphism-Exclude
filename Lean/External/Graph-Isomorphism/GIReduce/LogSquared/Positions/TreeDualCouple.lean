module

public import GIReduce.LogSquared.Positions.TreeDualImage

@[expose] public section

/-!
# Pair the inherited action with a natural model of the same simple quotient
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

open Function Module GI.LogSquared.Models Discrepancy
variable {F V T : Type} [Field F] [AddCommGroup V] [Module F V] [Group T]
    {J : Subgroup (V ≃ₗ[F] V)} (q : J →* T)

variable [Finite V] {p n : ℕ} (ho : Surjective q)
    (hz : q.ker ≤ center J) (C : NaturalCover T p n)

def atom_table (J : Subgroup (V ≃ₗ[F] V)) : CoverTable J := by
  classical
  let _ := Fintype.ofFinite J
  exact ⟨Finset.univ.toList,fun _ => Finset.mem_toList.mpr (Finset.mem_univ _),
    Finset.nodup_toList _⟩

def couple : Paired T p n where
  H := J
  eq := Classical.typeDecidableEq _
  elements := atom_table J
  q := q
  onto := ho
  central := hz
  model := C

local notation "P" => couple q ho hz C

abbrev inherited := J.subtype.comp (P).first

theorem inherited_kernel : (inherited q ho hz C).ker ≤ center (P).position := by
  intro x hx
  apply (P).central_first
  exact MonoidHom.mem_ker.mpr (J.subtype_injective (MonoidHom.mem_ker.mp hx))

theorem first_size : Nat.card (P).first.ker ≤ Nat.card C.field := by
  let _ := (P).secondTable
  let j (x : (P).first.ker) : (P).model.cover.project.ker :=
    ⟨(P).second x.val,MonoidHom.mem_ker.mpr (by
      change (P).model.cover.project ((P).second x.val) = 1
      rw [← (P).agree]
      change (P).q ((P).first x.val) = 1
      rw [MonoidHom.mem_ker.mp x.property,map_one])⟩
  have hi : Injective j := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm)
      (congrArg Subtype.val he)
  exact (Nat.card_le_card_of_injective j hi).trans (P).scalars

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

