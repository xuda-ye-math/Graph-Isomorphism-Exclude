module

public import GIE.Backend.Acting
public import GIReduce.LogSquared.Explicit.Program
public import GIReduce.Bound.Intersection.Numbered

@[expose] public section

/-! # Explicit group questions with a faithful numbering and trivial denominator -/

noncomputable section

namespace GIE.Acting

open GI GI.LogSquared.Explicit GI.FiniteAlgebra.Transport GI.Faithful

variable {G : Type} [Group G] {v t : ℕ} (D : Acting G v t)

def cover : Cover (Fin v) where
  group := D.embedding.range
  generators := D.gens.map D.embedding.rangeRestrict
  generated := by rw [listGroup_map,D.generated,
    Subgroup.map_top_of_surjective _ D.embedding.rangeRestrict_surjective]
  denominator := ⊥
  normal := Subgroup.normal_bot
  relations := []
  denominator_generated := by simp [listGroup]

def number : G ≃* D.cover.group := MonoidHom.ofInjective D.faithful

def send : G ≃* D.cover.denote :=
  D.number.trans (MulEquiv.ofBijective D.cover.project
    ⟨D.cover.project.ker_eq_bot_iff.mp D.cover.ker_project,D.cover.project_surjective⟩)

theorem quotientBound : GammaHat t D.cover.denote :=
  GammaHat.of_surjective D.send.toMonoidHom D.send.surjective D.small

@[simp] theorem number_val (g : G) : (D.number g).val = D.embedding g := rfl

theorem cover_gens : D.cover.generators.map D.cover.group.subtype =
    D.gens.map D.embedding := by
  change (D.gens.map D.embedding.rangeRestrict).map D.embedding.range.subtype = _
  rw [List.map_map]; rfl

theorem receive_val (g : D.cover.group) : D.embedding (D.number.symm g) = g.val := by
  rw [← number_val,D.number.apply_symm_apply]

def pack (r : Option (GeneratorCoset G)) : Reply D.cover :=
  r.map (GeneratorCoset.project D.number.toMonoidHom)

def receive (r : Reply D.cover) : Option (GeneratorCoset G) :=
  r.map (GeneratorCoset.project D.number.symm.toMonoidHom)

theorem unpack (r : Option (GeneratorCoset G)) (g : G) :
    D.send g ∈ projected D.cover (D.pack r) ↔ g ∈ answers r := by
  unfold projected pack answers
  rw [projected_solutions,projected_solutions]
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,he⟩
    exact D.send.injective (show D.send z = D.send g from he) ▸ hz
  · exact fun h => ⟨_,⟨g,h,rfl⟩,rfl⟩

theorem receive_correct {q : Request D.cover} {r : Reply D.cover} {X : Set G}
    (spec : ∀ g, D.send g ∈ q.solutions ↔ g ∈ X) (ok : Complete D.cover q.solutions r) :
    answers (D.receive r) = X := by
  unfold answers receive
  rw [projected_solutions,ok.1]
  ext g
  constructor
  · rintro ⟨a,h,rfl⟩
    obtain ⟨b,rfl⟩ := D.number.surjective a
    change D.number.symm (D.number b) ∈ X
    rw [D.number.symm_apply_apply]
    exact (spec b).mp h
  · exact fun h => ⟨D.number g,(spec g).mpr h,D.number.symm_apply_apply _⟩

theorem receive_small {q : Request D.cover} {r : Reply D.cover}
    (ok : Complete D.cover q.solutions r) {z : GeneratorCoset G} (h : D.receive r = some z) :
    z.generators.length ≤ (v+1)^2 := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
  simpa only [GeneratorCoset.project,List.length_map] using ok.2 b hb

theorem pack_number (r : Option (GeneratorCoset G)) :
    ambient D.cover (D.pack r) = r.map (GeneratorCoset.project D.embedding) := by
  cases r with
  | none => rfl
  | some a => simp only [pack,ambient,Option.map_some,GeneratorCoset.project,List.map_map]; rfl

theorem receive_number (r : Reply D.cover) :
    (D.receive r).map (GeneratorCoset.project D.embedding) = ambient D.cover r := by
  cases r with
  | none => rfl
  | some a =>
    simp only [receive,ambient,Option.map_some,GeneratorCoset.project,List.map_map]
    have e : D.embedding ∘ D.number.symm.toMonoidHom = D.cover.group.subtype :=
      funext D.receive_val
    rw [e]
    exact congrArg some (congrArg (GeneratorCoset.mk _) (D.receive_val a.rep))

end GIE.Acting
