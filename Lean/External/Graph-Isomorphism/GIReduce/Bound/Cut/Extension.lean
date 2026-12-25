module

public import GIReduce.Bound.Cut.Patch
public import GITheory.Group.Services.Search.Slice

@[expose] public section

/-!
# The top on the extended group

The induced action has the original image. Its kernel consists exactly of
the patch permutations. Hence the extension preserves the simple-section
bound, and its top keeps the terminal quotient's logarithmic bound.
-/

namespace GI.Faithful.Terminal

open GI.Bound

variable {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p)

def embed : x.cover.group →* t.extended :=
  Subgroup.inclusion (show x.cover.group ≤ t.extended from le_sup_right)

theorem embed_injective : Function.Injective t.embed :=
  Subgroup.inclusion_injective _

def join : (Fin t.m → t.K) →* t.extended :=
  (Subgroup.inclusion (show t.patch.range ≤ t.extended from le_sup_left)).comp
    t.patch.rangeRestrict

theorem split (e : t.extended) :
    ∃ (f : Fin t.m → t.K) (g : x.cover.group), e = t.join f * t.embed g := by
  obtain ⟨f,g,h⟩ := t.factors e
  exact ⟨f,g,Subtype.ext h⟩

def representative (a : Fin t.m) : {i // t.cell i = a} :=
  let i := Service.pick (List.finRange x.degree) (fun i => t.cell i = a)
    (by obtain ⟨j,hj⟩ := t.onto a; exact ⟨j,List.mem_finRange _,hj⟩)
  ⟨i.val,i.property.2⟩

def onCell (e : t.extended) (a : Fin t.m) := t.cell (e.val (t.representative a).val)

theorem onCell_factor (f : Fin t.m → t.K) (g : x.cover.group) (a : Fin t.m) :
    t.onCell (t.join f * t.embed g) a = t.action.toPerm g a := by
  change t.cell (t.applyAt f (g.val (t.representative a).val)) = _
  rw [t.same, t.forward, (t.representative a).property]

theorem onCell_apply (e : t.extended) (i : Fin x.degree) :
    t.onCell e (t.cell i) = t.cell (e.val i) := by
  obtain ⟨f,g,rfl⟩ := t.split e
  rw [t.onCell_factor]
  change _ = t.cell (t.applyAt f (g.val i))
  rw [t.same, t.forward]

theorem onCell_mul (e h : t.extended) (a : Fin t.m) :
    t.onCell (e * h) a = t.onCell e (t.onCell h a) := by
  obtain ⟨i,rfl⟩ := t.onto a
  rw [t.onCell_apply, t.onCell_apply, t.onCell_apply]
  rfl

theorem onCell_one (a : Fin t.m) : t.onCell 1 a = a := (t.representative a).property

def topMap : t.extended →* Equiv.Perm (Fin t.m) where
  toFun e :=
    { toFun := t.onCell e
      invFun := t.onCell e⁻¹
      left_inv a := by rw [← t.onCell_mul, inv_mul_cancel, t.onCell_one]
      right_inv a := by rw [← t.onCell_mul, mul_inv_cancel, t.onCell_one] }
  map_one' := Equiv.ext t.onCell_one
  map_mul' e h := Equiv.ext (t.onCell_mul e h)

theorem topMap_apply (e : t.extended) (i : Fin x.degree) :
    t.topMap e (t.cell i) = t.cell (e.val i) := t.onCell_apply e i

theorem topMap_factor (f : Fin t.m → t.K) (g : x.cover.group) :
    t.topMap (t.join f * t.embed g) = t.action.toPerm g :=
  Equiv.ext (t.onCell_factor f g)

theorem topMap_embed (g : x.cover.group) : t.topMap (t.embed g) = t.action.toPerm g := by
  simpa only [map_one, one_mul] using t.topMap_factor 1 g

theorem topMap_join (f : Fin t.m → t.K) : t.topMap (t.join f) = 1 := by
  simpa only [map_one, mul_one] using t.topMap_factor f 1

theorem topMap_range : t.topMap.range = t.action.toPerm.range := by
  ext a
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨f,g,rfl⟩ := t.split e
    exact ⟨g,(t.topMap_factor f g).symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,t.topMap_embed g⟩

theorem topMap_ker : t.topMap.ker = t.join.range := by
  ext e
  constructor
  · obtain ⟨f,g,rfl⟩ := t.split e
    rw [MonoidHom.mem_ker, t.topMap_factor]
    intro hg
    have he : t.embed g = t.join (fun _ => ⟨g,hg⟩) :=
      Subtype.ext (t.whole ⟨g,hg⟩).symm
    rw [he, ← map_mul]
    exact ⟨_,rfl⟩
  · rintro ⟨f,rfl⟩
    exact t.topMap_join f

theorem extended_class : GammaHat d t.extended := by
  apply GammaHat.extension t.topMap.rangeRestrict
  · rw [MonoidHom.ker_rangeRestrict, t.topMap_ker]
    apply GammaHat.of_surjective t.join.rangeRestrict t.join.rangeRestrict_surjective
    exact GammaHat.pi (fun _ => x.group_class.subgroup _)
  · rw [t.topMap_range]
    exact GammaHat.of_surjective t.action.toPerm.rangeRestrict
      t.action.toPerm.rangeRestrict_surjective x.group_class

theorem extended_top :
    (Nat.clog 2 (Nat.card (t.extended ⧸ t.topMap.ker)) + 1)^2 ≤
      x.degree * (p.eval (Scales.mk d).P (logSize x.degree + 1))^2 := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange t.topMap).toEquiv, t.topMap_range,
    ← Nat.card_congr (QuotientGroup.quotientKerEquivRange t.action.toPerm).toEquiv]
  exact t.top

end GI.Faithful.Terminal
