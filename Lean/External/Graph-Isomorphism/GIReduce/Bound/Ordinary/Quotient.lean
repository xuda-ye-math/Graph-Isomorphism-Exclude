module

public import GIReduce.Bound.Ordinary.Frame

@[expose] public section

/-!
# Numbered quotient presentations

The permutation cover may have simple sections of arbitrary degree.
Only its quotient needs a section bound. Mapping the denominator as
well as both cosets makes the transported request a full internal
intersection in that quotient.
-/

namespace GI.Faithful.Numbered

variable {d s u : ℕ} {G H : Type} [Group G] [Group H] (R : Numbered u s G)
    (f : G →* H) (rels : List G)

def readMap : R.action.range →* H := f.comp R.equiv.symm.toMonoidHom

theorem read_ker : (R.readMap f).ker = f.ker.map R.action.rangeRestrict := by
  apply Subgroup.ext
  intro y
  obtain ⟨x,rfl⟩ := R.equiv.surjective y
  change f (R.equiv.symm (R.equiv x)) = 1 ↔ ∃ z ∈ f.ker, R.equiv z = R.equiv x
  rw [R.equiv.symm_apply_apply]
  exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨z,hz,he⟩ => R.equiv.injective he ▸ hz⟩

variable (hr : listGroup rels = f.ker)

def withKernel (hr : listGroup rels = f.ker) : Cover (Fin s) where
  group := R.action.range
  generators := R.cover.generators
  generated := R.cover.generated
  denominator := (R.readMap f).ker
  normal := inferInstance
  relations := compressWith R.member (rels.map R.action.rangeRestrict)
  denominator_generated := by
    rw [listGroup_compressWith R.member_spec,listGroup_map,hr,R.read_ker]

theorem pack_full (a : GeneratorCoset G) (ha : f.ker ≤ listGroup a.generators) :
    (R.readMap f).ker ≤ listGroup (R.pack a).generators := by
  change (R.readMap f).ker ≤
    listGroup (compressWith R.member (a.generators.map R.action.rangeRestrict))
  rw [R.read_ker,listGroup_compressWith R.member_spec,listGroup_map]
  exact Subgroup.map_mono ha

theorem bound (h : GammaHat d H) : GammaHat d (R.withKernel f rels hr).denote :=
  GammaHat.of_injective (QuotientGroup.quotientKerEquivRange (R.readMap f)).toMonoidHom
    (QuotientGroup.quotientKerEquivRange (R.readMap f)).injective (h.subgroup _)

variable (h : GammaHat d H) (a b : GeneratorCoset G)
    (ha : f.ker ≤ listGroup a.generators) (hb : f.ker ≤ listGroup b.generators)

def internal : Internal d where
  degree := s
  cover := R.withKernel f rels hr
  classBound := R.bound f rels hr h
  left := R.pack a
  right := R.pack b
  left_full := R.pack_full f a ha
  right_full := R.pack_full f b hb

theorem internal_compact : (R.internal f rels hr h a b ha hb).Compact := by
  refine ⟨(R.request a b).compact.1,?_,R.pack_length _,R.pack_length _⟩
  have ht := compressWith_length R.action.range.subtype R.action.range.subtype_injective
    R.member_spec (rels.map R.action.rangeRestrict)
  rw [Nat.card_fin,← pow_two] at ht
  exact ht

theorem internal_length : (R.internal f rels hr h a b ha hb).measure ≤ (s+2)^5 :=
  (R.internal f rels hr h a b ha hb).compressed_size (R.internal_compact f rels hr h a b ha hb)

theorem internal_card [Finite H] :
    Nat.card (R.internal f rels hr h a b ha hb).cover.denote ≤ Nat.card H :=
  (Nat.card_congr (QuotientGroup.quotientKerEquivRange (R.readMap f)).toEquiv).le.trans
    (Subgroup.card_le_card_group _)

theorem internal_recover (z : Option (GeneratorCoset R.action.range))
    (hz : (R.internal f rels hr h a b ha hb).Good z) :
    (GeneratorCoset.interpret (R.recover z)).solutions = a.solutions ∩ b.solutions :=
  R.recover_exact a b z hz

theorem internal_short (z : Option (GeneratorCoset R.action.range))
    (hz : (R.internal f rels hr h a b ha hb).Good z)
    (c : GeneratorCoset G) (he : R.recover z = some c) :
    c.generators.length ≤ s^2 := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [GeneratorCoset.project,List.length_map]
  exact hz.2 v hv

end GI.Faithful.Numbered
