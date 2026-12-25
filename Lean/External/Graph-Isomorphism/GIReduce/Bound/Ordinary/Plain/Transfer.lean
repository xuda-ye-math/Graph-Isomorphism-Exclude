module

public import GIReduce.Bound.Ordinary.Linear.Pure

@[expose] public section

/-!
# Faithful intersections as requests over a trivial top

The top uses no points, the local action is the original permutation
representation, and there is exactly one coordinate. The inverse map
reads bounded prefixes of untrusted replies before recompression.
-/

namespace GI.Faithful.Ordinary.Plain

open GI.Tables

def empty : Cover (Fin 0) where
  group := ⊤
  generators := []
  generated := (noExtra 0).generated
  denominator := ⊥
  normal := inferInstance
  relations := []
  denominator_generated := by simp [listGroup]

def top (d : ℕ) : TopBase d where
  degree := 0
  cover := empty
  classBound := GammaHat.of_surjective _ empty.project_surjective (noExtra d).classBound
  cyclicLifts := []
  normal := by
    rw [List.map_nil,show listGroup ([] : List empty.denote) = ⊥ by simp [listGroup]]
    infer_instance
  cyclic := by
    rw [List.map_nil,show listGroup ([] : List empty.denote) = ⊥ by simp [listGroup]]
    infer_instance

variable {d : ℕ} (x : Input d)

def base : LocalBase d where
  degree := x.degree
  group := x.cover.group
  classBound := x.group_class
  gens := x.cover.generators
  generated := x.cover.generated

abbrev GroupPair := empty.group × x.cover.group

def attach : x.cover.group →* Wreath (GroupPair x) (Fin 1) :=
  (Pair.embed _).comp (MonoidHom.inr _ _)

def remove : Wreath (GroupPair x) (Fin 1) →* x.cover.group :=
  (MonoidHom.snd _ _).comp (Pair.base _)

theorem inverse : Function.LeftInverse (remove x) (attach x) := fun _ => rfl

theorem fill (A : Subgroup (Wreath (GroupPair x) (Fin 1))) :
    (Wreath.map (Fin 1) (empty.project.prodMap (MonoidHom.id x.cover.group))).ker ≤ A := by
  intro y hy
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hy
  have he : y = 1 := by
    apply Wreath.ext _ ho
    funext i
    have h : Subsingleton empty.group := by
      change Subsingleton (⊤ : Subgroup (Equiv.Perm (Fin 0)))
      infer_instance
    exact Prod.ext (Subsingleton.elim _ _) (congrArg (@Prod.snd empty.denote x.cover.group)
      (show (empty.project (y.base i).1,(y.base i).2) = (1,1) from hb i))
  exact he.symm ▸ A.one_mem

variable (hd : 5 ≤ d)

def request (hd : 5 ≤ d) : Short d where
  J := top d
  B := base x
  q := 1
  positive := le_rfl
  short := (by decide : 1 ≤ 5).trans hd
  left := x.left.project (attach x)
  right := x.right.project (attach x)
  left_full := fill x _
  right_full := fill x _

theorem topLog : (request x hd).topLog = 0 := by
  change Nat.clog 2 (Nat.card empty.denote) = 0
  rw [← Subgroup.index_eq_card]
  change Nat.clog 2 (⊥ : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin 0)))).index = 0
  rw [Subgroup.index_bot,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩]
  simp

theorem index : (request x hd).J.logIndex = 0 := by
  have h := topLog x hd
  let J := (request x hd).J
  have he : J.cyclicLifts = [] := rfl
  have hu : J.subgroup = ⊥ := by
    rw [TopBase.subgroup,he,List.map_nil]
    simp [listGroup]
  change Nat.clog 2 (Nat.card (J.cover.denote ⧸ J.subgroup)) = 0
  rw [← Subgroup.index_eq_card,hu,Subgroup.index_bot]
  exact h

def truncate (z : (request x hd).Reply) : (request x hd).Reply :=
  z.map fun a => ⟨a.generators.take ((request x hd).measure^8),a.rep⟩

theorem truncate_exact (z : (request x hd).Reply) (hz : (request x hd).Good z) :
    truncate x hd z = z := by
  cases z with
  | none => rfl
  | some a => simp only [truncate,Option.map_some,List.take_of_length_le (hz.2 a rfl)]

def recover (z : (request x hd).Reply) : x.Reply :=
  shrink x.toInternal.numbered ((truncate x hd z).map (GeneratorCoset.project (remove x)))

theorem recover_good (z : (request x hd).Reply) (hz : (request x hd).Good z) :
    x.Good (recover x hd z) := by
  have he : (GeneratorCoset.interpret (truncate x hd z)).solutions =
      (x.left.project (attach x)).solutions ∩ (x.right.project (attach x)).solutions := by
    rw [truncate_exact x hd z hz]
    exact hz.1
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,
    ← Set.image_inter (inverse x).injective] at he
  exact ⟨(shrink_exact _ _).trans ((projected_solutions (remove x) _).trans
    ((congrArg (Set.image (remove x)) he).trans ((inverse x).image_image _))),shrink_compact _ _⟩

end GI.Faithful.Ordinary.Plain
