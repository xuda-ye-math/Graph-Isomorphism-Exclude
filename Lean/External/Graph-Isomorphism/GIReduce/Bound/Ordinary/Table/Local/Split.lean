module

public import GIReduce.Bound.Ordinary.Table.Substitute

@[expose] public section

/-!
# Separating the top and local actions of a table group

The table algorithm keeps its original numbered group. At each
outgoing question we can instead use two jointly faithful actions.
The image of the first supplies the top and the image of the second
shares a disjoint union with the auxiliary permutation domain.
-/

namespace GI.Faithful.Ordinary.Table.Local

open GI.Tables GI.Bound

variable {G : Type} [Group G] {d s : ℕ}

structure Split (R : Numbered d s G) where
  b : ℕ
  t : ℕ
  top : G →* Perm b
  localAction : G →* Perm t
  joint : Function.Injective (top.prod localAction)
  top_le : b ≤ s
  local_le : t ≤ s

namespace Split

variable {t : ℕ} (R : Numbered d s G) (v : G →* Perm t)
    (hv : Function.Injective v) (hle : t ≤ s)

def allLocal : Split R where
  b := 0
  t := t
  top := 1
  localAction := v
  joint := fun _ _ h => hv (congrArg Prod.snd h)
  top_le := Nat.zero_le _
  local_le := hle

theorem allLocal_log :
    Nat.clog 2 (Nat.card (allLocal R v hv hle).top.range) = 0 := by
  change Nat.clog 2 (Nat.card (1 : G →* Perm 0).range) = 0
  rw [Nat.card_of_subsingleton (1 : (1 : G →* Perm 0).range), Nat.clog_one_right]

def image {u : ℕ} (f : G →* Perm u) : Numbered d u f.range where
  action := f.range.subtype
  injective := f.range.subtype_injective
  gens := R.gens.map f.rangeRestrict
  generated := by
    rw [listGroup_map, R.generated,
      Subgroup.map_top_of_surjective _ f.rangeRestrict_surjective]
  classBound := GammaHat.of_surjective _ f.rangeRestrict_surjective R.classBound

variable {R} (S : Split R)

abbrev head := image R S.top

abbrev tail := image R S.localAction

def auxiliary (Z : LocalBase d) : LocalBase d where
  degree := S.t + Z.degree
  group := (addAuxiliary S.tail Z).action.range
  classBound := GammaHat.of_surjective _ (addAuxiliary S.tail Z).action.rangeRestrict_surjective
    (addAuxiliary S.tail Z).classBound
  gens := (cover (addAuxiliary S.tail Z)).generators
  generated := (cover (addAuxiliary S.tail Z)).generated

theorem head_length : S.head.gens.length = R.gens.length := List.length_map _

theorem auxiliary_length (Z : LocalBase d) :
    (S.auxiliary Z).gens.length = R.gens.length + Z.gens.length := by
  simp only [auxiliary, cover, addAuxiliary, tail, image, productGenerators,
    List.length_map, List.length_append]

end Split
end GI.Faithful.Ordinary.Table.Local
