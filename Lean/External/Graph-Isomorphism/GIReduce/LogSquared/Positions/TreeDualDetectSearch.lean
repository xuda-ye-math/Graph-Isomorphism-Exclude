module

public import GIReduce.LogSquared.Positions.TreeDualDetectFactor

@[expose] public section

/-!
# Large lifts for which any ordering of each simple quotient can be scanned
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
open Function GI.Abelian.Heavy
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)] (b : ℕ)

open GI.LogSquared.Models
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (σ : G →* (V ≃ₗ[F] V)) [Finite G] [Finite F] [Finite V]
    [IsSemisimpleModule (Family.algebra σ) V]
    {p r : ℕ} [CharP F p] [Fact p.Prime]

namespace Detect
def Searchable (p : ℕ) (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] : Prop :=
  ∀ [DecidableEq T] (B : CoverTable T), ∃ y : Models.Answer B.rows.length,
    Models.scan B.rows = some y ∧ Models.Ready B.all y ∧ y.1.val.p = p

abbrev Recognized (G : Type) [Group G] (p r : ℕ) :=
  {k : High G p r // ∀ i, Searchable p (k.T i)}

include σ hq in
theorem assemble [Group.IsSolvable q.ker] (hi : Injective σ)
    (hs : (layer q P).index ≤ 2^(sectionBits r))
    (hm : ∀ i : Kept P (discard P (sectionBits r)),
      ∃ w, Nonempty (NaturalCover (simpleType P i.val) p w))
    (ha : ∀ i : Kept P (discard P (sectionBits r)), Searchable p (simpleType P i.val))
    {m : ℕ} (hb : Nat.card G ≤ 2^m)
    (hd : IsPGroup p (jointDefect (remainder q P (discard P (sectionBits r))) m)) :
    Nonempty (Recognized G p r) := by
  classical
  let D := discard P (sectionBits r)
  let B := Passive.retained q P D
  let π := remainder q P D
  have hn : B.Normal := pull_normal q P _
  have := restrict_normal σ B
  have := jointDefect_normal π m
  have he : jointDefect π m = ⊥ := by
    apply bot_unique
    refine (no_primary (σ.comp B.subtype) _ hd).trans ?_
    exact ((MonoidHom.ker_eq_bot_iff (σ.comp B.subtype)).mpr (hi.comp B.subtype_injective)).le
  let _ := remainder_solvable q P D
  let _ := last_normal B m
  have hc := B.card_le_card_group.trans hb
  let _ := Terminal.perfect B m hc
  have hu := remainder_onto q hq P D
  refine ⟨⟨{ E := Terminal.last B m
             I := Kept P D
             T := fun i => simpleType P i.val
             projection := lastRead B π m
             onto := last_surjective B π hu m
             central := last_central B π hu m hc he
             small := small_last _ B m (small_pull q P _ hs)
             large := fun i => lt_of_not_ge (fun h => i.property ((discarded P _ _).mpr h))
             width := fun i => (hm i).choose
             model := fun i => (hm i).choose_spec.some },ha⟩⟩

end Detect

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end
