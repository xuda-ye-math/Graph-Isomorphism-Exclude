module

public import GIReduce.Bound.Intersection.Encoding
public import GITheory.Bound.Intersection.ComputedLifts

@[expose] public section

/-!
# Sending a compressed faithful request

The child receives only numbered permutations. The parent retains the
equivalence with the original image. Compression and inverse images use the
verified stabilizer chain on the numbered permutation domain.
-/

namespace GI.Faithful

variable {G H : Type*} [Group G] [Group H]

theorem projected_solutions (f : G →* H) (r : Option (GeneratorCoset G)) :
    (GeneratorCoset.interpret (r.map (GeneratorCoset.project f))).solutions =
      f '' (GeneratorCoset.interpret r).solutions := by
  cases r with
  | none => exact (Set.image_empty _).symm
  | some a => exact a.project_correct _

/-- A concrete permutation representation carrying ambient generators. -/
structure Numbered (d s : ℕ) (G : Type*) [Group G] where
  action : G →* Perm s
  injective : Function.Injective action
  gens : List G
  generated : listGroup gens = ⊤
  classBound : GammaHat d G

namespace Numbered

variable {d s : ℕ} (R : Numbered d s G)

def inverse (x : R.action.range) : G :=
  Lifts.preimage R.action (MonoidHom.id _) R.action R.gens x.val

theorem inverse_spec (x : R.action.range) : R.action (R.inverse x) = x.val := by
  have hx : x.val ∈ (listGroup R.gens).map R.action := by
    rw [R.generated, Subgroup.map_top]
    exact x.property
  exact (Lifts.preimage_spec R.action (MonoidHom.id _) R.injective (fun _ _ e => e)
    R.action R.gens x.val hx).2

def equiv : G ≃* R.action.range where
  toFun := R.action.rangeRestrict
  invFun := R.inverse
  left_inv x := R.injective (R.inverse_spec (R.action.rangeRestrict x))
  right_inv x := Subtype.ext (R.inverse_spec x)
  map_mul' := map_mul R.action.rangeRestrict

def member : List R.action.range → R.action.range → Bool :=
  Sift.fastMember (RightAction.ofPerm R.action.range.subtype) (List.finRange s)

theorem member_spec : MembershipSpec R.member := by
  apply Sift.fastMember_correct _ _ _ List.mem_finRange
  rw [RightAction.toPerm_ofPerm]
  exact R.action.range.subtype_injective

def cover : Cover (Fin s) where
  group := R.action.range
  generators := compressWith R.member (R.gens.map R.action.rangeRestrict)
  generated := by
    rw [listGroup_compressWith R.member_spec, listGroup_map, R.generated,
      Subgroup.map_top_of_surjective _ R.action.rangeRestrict_surjective]
  denominator := ⊥
  normal := Subgroup.normal_bot
  relations := []
  denominator_generated := by simp [listGroup]

def pack (a : GeneratorCoset G) : GeneratorCoset R.cover.group :=
  ⟨compressWith R.member (a.generators.map R.action.rangeRestrict), R.action.rangeRestrict a.rep⟩

theorem pack_solutions (a : GeneratorCoset G) :
    (R.pack a).solutions = R.equiv '' a.solutions := by
  change RightSet (listGroup (compressWith R.member (a.generators.map R.action.rangeRestrict)))
    (R.action.rangeRestrict a.rep) = _
  rw [listGroup_compressWith R.member_spec]
  exact a.project_correct R.action.rangeRestrict

theorem pack_length (a : GeneratorCoset G) :
    (R.pack a).generators.length ≤ s ^ 2 := by
  have he := compressWith_length R.action.range.subtype R.action.range.subtype_injective R.member_spec
    (a.generators.map R.action.rangeRestrict)
  rw [Nat.card_fin] at he
  rw [Nat.pow_two]
  exact he

/-- The two input cosets are compressed independently, as is the ambient list. -/
def request (S T : GeneratorCoset G) : Input d where
  degree := s
  cover := R.cover
  classBound := GammaHat.of_surjective _ R.cover.project_surjective
    (GammaHat.of_surjective _ R.action.rangeRestrict_surjective R.classBound)
  left := R.pack S
  right := R.pack T
  left_full := bot_le
  right_full := bot_le
  faithful := rfl
  compact := by
    refine ⟨?_, Nat.zero_le _, R.pack_length S, R.pack_length T⟩
    have he := compressWith_length R.action.range.subtype R.action.range.subtype_injective R.member_spec
      (R.gens.map R.action.rangeRestrict)
    rw [Nat.card_fin] at he
    rw [Nat.pow_two]
    exact he

theorem request_length (S T : GeneratorCoset G) :
    (R.request S T).toInternal.measure ≤ (s + 2) ^ 5 :=
  (R.request S T).toInternal.compressed_size (R.request _ _).compact

theorem request_target (S T : GeneratorCoset G) :
    (R.request S T).toInternal.target = R.equiv '' (S.solutions ∩ T.solutions) := by
  change (R.pack S).solutions ∩ (R.pack T).solutions = _
  rw [R.pack_solutions, R.pack_solutions, Set.image_inter R.equiv.injective]
  rfl

def recover (r : Option (GeneratorCoset R.action.range)) : Option (GeneratorCoset G) :=
  r.map (GeneratorCoset.project R.equiv.symm.toMonoidHom)

theorem recover_exact (S T : GeneratorCoset G) (r : Option (GeneratorCoset R.action.range))
    (h : (R.request S T).toInternal.Good r) :
    (GeneratorCoset.interpret (R.recover r)).solutions = S.solutions ∩ T.solutions := by
  have he : (GeneratorCoset.interpret r).solutions = R.equiv '' (S.solutions ∩ T.solutions) :=
    h.1.trans (R.request_target S T)
  unfold recover
  rw [projected_solutions, he, Set.image_image]
  simp

end Numbered

end GI.Faithful
