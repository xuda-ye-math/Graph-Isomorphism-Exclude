module

public import GIReduce.Bound.Ordinary.Linear.Walk

@[expose] public section

/-!
# A top intersection as a short request

The auxiliary domain has zero points. Returned generator lists are
read only up to the agreed response bound, then recompressed in the
original permutation representation.
-/

namespace GI.Faithful.TopQuestion

open GI.Tables

variable {d : ℕ} (t : TopQuestion d)

abbrev Augmented := Wreath (t.J.cover.group × (noExtra d).group) (Fin t.q)

def attach : t.Source →* t.Augmented := Wreath.map _ (MonoidHom.inl _ _)

def remove : t.Augmented →* t.Source := Wreath.map _ (MonoidHom.fst _ _)

theorem retract : Function.LeftInverse t.remove t.attach := fun _ => rfl

theorem augment (g : t.Augmented) : t.attach (t.remove g) = g := by
  refine Wreath.ext ?_ rfl
  funext i
  have : Subsingleton (noExtra d).group := by
    change Subsingleton (⊤ : Subgroup (Equiv.Perm (Fin 0)))
    infer_instance
  exact Prod.ext rfl (Subsingleton.elim _ _)

theorem attach_full (a : GeneratorCoset t.Source) (h : t.target.ker ≤ listGroup a.generators) :
    (Wreath.map (Fin t.q) (t.J.cover.project.prodMap (MonoidHom.id (noExtra d).group))).ker ≤
      listGroup (a.project t.attach).generators := by
  rw [GeneratorCoset.project,listGroup_map]
  intro z hz
  refine ⟨_,h ?_,t.augment z⟩
  apply (Wreath.map_kernel _ _).mpr
  obtain ⟨hp,ho⟩ := (Wreath.map_kernel _ _).mp hz
  exact ⟨fun i => congrArg Prod.fst (show
    (t.J.cover.project (z.base i).1,(z.base i).2) = (1,1) from hp i),ho⟩

def pureTop : Short d where
  J := t.J
  B := noExtra d
  q := t.q
  positive := t.positive
  short := t.short
  left := t.left.project t.attach
  right := t.right.project t.attach
  left_full := t.attach_full _ t.left_full
  right_full := t.attach_full _ t.right_full

def display : Numbered t.points t.points t.Source where
  action := t.faithful
  injective := t.faithful_injective
  gens := Wreath.generators t.q t.J.cover.generators
  generated := Wreath.generators_spec _ t.J.cover.generated
  classBound := GammaHat.of_injective t.faithful t.faithful_injective
    (GammaHat.perm (by simp))

def truncate (z : t.pureTop.Reply) : t.pureTop.Reply :=
  z.map fun a => ⟨a.generators.take (t.pureTop.measure^8),a.rep⟩

theorem truncate_exact (z : t.pureTop.Reply) (hz : t.pureTop.Good z) : t.truncate z = z := by
  cases z with
  | none => rfl
  | some a => simp only [truncate,Option.map_some,List.take_of_length_le (hz.2 a rfl)]

theorem truncate_length (z : t.pureTop.Reply) (a : GeneratorCoset t.pureTop.Source)
    (h : t.truncate z = some a) : a.generators.length ≤ t.pureTop.measure^8 := by
  obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.length_take]
  exact min_le_left _ _

def read (z : t.pureTop.Reply) : t.Reply :=
  shrink t.display ((t.truncate z).map (GeneratorCoset.project t.remove))

theorem read_length (z : t.pureTop.Reply) (a : GeneratorCoset t.Source)
    (h : t.read z = some a) : a.generators.length ≤ t.measure^4 :=
  (shrink_compact t.display _ a h).trans
    ((Nat.pow_le_pow_left t.points_bound 2).trans_eq (pow_mul _ 2 2).symm)

theorem read_good (z : t.pureTop.Reply) (hz : t.pureTop.Good z) : t.Good (t.read z) := by
  have he : (GeneratorCoset.interpret (t.truncate z)).solutions =
      (t.left.project t.attach).solutions ∩ (t.right.project t.attach).solutions := by
    rw [t.truncate_exact z hz]
    exact hz.1
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,
    ← Set.image_inter t.retract.injective] at he
  exact ⟨(shrink_exact t.display _).trans ((projected_solutions t.remove _).trans
    ((congrArg (Set.image t.remove) he).trans (t.retract.image_image _))),t.read_length z⟩

end GI.Faithful.TopQuestion
