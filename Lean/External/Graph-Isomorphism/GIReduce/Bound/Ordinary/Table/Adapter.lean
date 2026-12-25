module

public import GIReduce.Bound.Ordinary.Scope
public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# Wreath questions over a small top

Send the faithful base of a table reduction as the top of a short
request. Keep its single auxiliary group as the local factor. This
conversion has no dependence on the permutation degree of the base
in the local degree inequality.
-/

namespace GI.Faithful.Ordinary.Table

open GI.Tables

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

def cover : Cover (Fin s) where
  group := R.action.range
  generators := R.gens.map R.action.rangeRestrict
  generated := by rw [listGroup_map,R.generated,
    Subgroup.map_top_of_surjective _ R.action.rangeRestrict_surjective]
  denominator := ⊥
  normal := Subgroup.normal_bot
  relations := []
  denominator_generated := by simp [listGroup]

def top : TopBase d where
  degree := s
  cover := cover R
  classBound := GammaHat.of_surjective _ (cover R).project_surjective
    (GammaHat.of_surjective R.action.rangeRestrict R.action.rangeRestrict_surjective R.classBound)
  cyclicLifts := []
  normal := by
    rw [List.map_nil,show listGroup ([] : List (cover R).denote) = ⊥ by simp [listGroup]]
    infer_instance
  cyclic := by
    rw [List.map_nil,show listGroup ([] : List (cover R).denote) = ⊥ by simp [listGroup]]
    infer_instance

variable (w : Tables.Question d G)

abbrev Target := Wreath ((cover R).group × w.extra.group) (Fin w.problem.q)

def forward : w.problem.Source →* Target R w :=
  Wreath.map _ (R.equiv.toMonoidHom.prodMap (MonoidHom.id _))

def backward : Target R w →* w.problem.Source :=
  Wreath.map _ (R.equiv.symm.toMonoidHom.prodMap (MonoidHom.id _))

theorem inverse : Function.LeftInverse (backward R w) (forward R w) := by
  intro y
  refine Wreath.ext ?_ rfl
  funext i
  exact Prod.ext (R.equiv.symm_apply_apply _) rfl

theorem full (H : Subgroup (Target R w)) :
    (Wreath.map (Fin w.problem.q) ((cover R).project.prodMap (MonoidHom.id w.extra.group))).ker ≤ H := by
  intro y hy
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hy
  have he : y = 1 := by
    apply Wreath.ext _ ho
    funext i
    have hu : (y.base i).1 ∈ (cover R).project.ker :=
      MonoidHom.mem_ker.mpr (congrArg Prod.fst (hb i))
    rw [Cover.ker_project] at hu
    exact Prod.ext (Subgroup.mem_bot.mp hu)
      (congrArg (@Prod.snd (cover R).denote w.extra.group) (hb i))
  exact he.symm ▸ H.one_mem

def request : Short d where
  J := top R
  B := w.extra
  q := w.problem.q
  positive := w.problem.positive
  short := w.problem.short
  left := w.problem.left.project (forward R w)
  right := w.problem.right.project (forward R w)
  left_full := full R w _
  right_full := full R w _

theorem order : Nat.card (cover R).denote = Nat.card G := by
  have he := (cover R).order
  rw [show (cover R).denominator = ⊥ from rfl,Subgroup.card_bot,one_mul] at he
  exact he.trans (Nat.card_congr R.equiv.symm.toEquiv)

theorem topLog : (request R w).topLog = Nat.clog 2 (Nat.card G) :=
  congrArg (Nat.clog 2) (order R)

theorem index : (request R w).J.logIndex = Nat.clog 2 (Nat.card G) := by
  let J := (request R w).J
  have he : J.cyclicLifts = [] := rfl
  have hu : J.subgroup = ⊥ := by
    rw [TopBase.subgroup,he,List.map_nil]
    simp [listGroup]
  change Nat.clog 2 (Nat.card (J.cover.denote ⧸ J.subgroup)) = _
  rw [← Subgroup.index_eq_card,hu,Subgroup.index_bot]
  exact topLog R w

def truncate (z : (request R w).Reply) : (request R w).Reply :=
  z.map fun a => ⟨a.generators.take ((request R w).measure^8),a.rep⟩

theorem truncate_exact (z : (request R w).Reply) (hz : (request R w).Good z) :
    truncate R w z = z := by
  cases z with
  | none => rfl
  | some a => simp only [truncate,Option.map_some,List.take_of_length_le (hz.2 a rfl)]

def recover (z : (request R w).Reply) : w.Reply :=
  shrink (w.problem.group (addAuxiliary R w.extra))
    ((truncate R w z).map (GeneratorCoset.project (backward R w)))

theorem recover_good (z : (request R w).Reply) (hz : (request R w).Good z) :
    w.Good s (recover R w z) := by
  have he : (GeneratorCoset.interpret (truncate R w z)).solutions =
      (w.problem.left.project (forward R w)).solutions ∩
      (w.problem.right.project (forward R w)).solutions := by
    rw [truncate_exact R w z hz]
    exact hz.1
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,
    ← Set.image_inter (inverse R w).injective] at he
  exact ⟨(shrink_exact _ _).trans ((projected_solutions (backward R w) _).trans
    ((congrArg (Set.image (backward R w)) he).trans ((inverse R w).image_image _))),
    shrink_compact _ _⟩

end GI.Faithful.Ordinary.Table
