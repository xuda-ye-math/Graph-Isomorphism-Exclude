module

public import GIReduce.Bound.Ordinary.Matching.Projection

@[expose] public section

/-!
# Paying for the two side images

The upper answer is a subgroup of the independent product on
homogeneous elements. A single sift on that larger product
bounds every future projected coset, including correlated ones.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables GI.Faithful.Inflated

variable {d a : ℕ} {j : Internal d} (F : Frame j) {hd : 5 ≤ d} (c : Rules)
    {B U : Slice (j.single hd).J} (w : PerfectStep B U) (ord : ExceptionalOrder.{0} d a)

def both : Pair (j.single hd) →* Perm (dimension w ord + dimension w ord) :=
  let t := j.single hd
  let D := (w.recover hd ord).1
  (Wreath.square (Perfect.numbered t D).action).comp ((image t D).prodMap (image t D))

theorem both_class : GammaHat d (both w ord).range := by
  let R := Perfect.numbered (j.single hd) (w.recover hd ord).1
  let K := (Inflated.square R).action
  have he : (both w ord).range ≤ K.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨_,rfl⟩
  exact GammaHat.of_injective (Subgroup.inclusion he) (Subgroup.inclusion_injective _)
    (GammaHat.of_surjective _ K.rangeRestrict_surjective (Inflated.square R).classBound)

theorem both_kernel (g : Pair (j.single hd)) (h : both w ord g = 1) :
    representation w ord g.1 = representation w ord g.2 := by
  let t := j.single hd
  let D := (w.recover hd ord).1
  let R := Perfect.numbered t D
  have h₁ : ((image t D).prodMap (image t D)) g = 1 :=
    (Inflated.square R).injective (h.trans (map_one (Inflated.square R).action).symm)
  have h₂ : image t D g.1 = image t D g.2 :=
    (congrArg Prod.fst h₁).trans (congrArg Prod.snd h₁).symm
  exact congrArg R.action h₂

def independent (t : TopQuestion d) : GeneratorCoset (Pair t) :=
  ⟨productGenerators t.left.generators t.right.generators,1⟩

abbrev model :=
  let t := j.single hd
  compare t.faithful t.faithful_injective (both w ord) (both_class w ord)
    (representation w ord) (independent t)

theorem both_order (z : (j.single hd).Pairs) (hz : (j.single hd).Valid U z)
    (x : GeneratorCoset (Pair (j.single hd))) (hx : z.answer = some x) :
    Nat.clog 2 (Nat.card ((listGroup x.generators).map (both w ord))) ≤ (model w ord).order := by
  rw [Problem.order_eq]
  apply Nat.clog_mono_right
  apply Subgroup.card_le_of_le
  apply Subgroup.map_mono
  change listGroup x.generators ≤ listGroup (productGenerators _ _)
  rw [listGroup_product,homogeneous _ _ z x hz hx]
  exact inf_le_left

theorem both_extent :
    dimension w ord + dimension w ord + 1 ≤ (extent a).eval (Scales.mk d).P j.measure := by
  have hm := dimension_le w ord
  have hp : 0 < (Perfect.dimension a).eval (Scales.mk d).P j.measure := by omega
  exact (Nat.le_succ _).trans (hm.trans ((Nat.le_mul_of_pos_right _ hp).trans
    ((Nat.le_add_left _ _).trans (extent_le (hd := hd)))))

def imageProjection (h : Affordable F hd c (model w ord).order) :
    Projection F c w ord where
  size := dimension w ord + dimension w ord
  action := both w ord
  bounded := both_class w ord
  small := both_extent w ord
  order z hz x hx := Affordable.mono F hd c h (both_order w ord z hz x hx)
  kernel _ _ _ _ g _ := both_kernel w ord g

def Available : Prop :=
  ready F hd (representation w ord) = true ∨ Affordable F hd c (model w ord).order

instance : Decidable (Available F c w ord) := by
  unfold Available
  infer_instance

def select (hu : U.group ≤ F.kernel) (h : Available F c w ord) : Projection F c w ord :=
  if hs : ready F hd (representation w ord) = true then slotProjection hu hs
  else imageProjection F c w ord (h.resolve_left hs)

end GI.Faithful.Ordinary.Matching
