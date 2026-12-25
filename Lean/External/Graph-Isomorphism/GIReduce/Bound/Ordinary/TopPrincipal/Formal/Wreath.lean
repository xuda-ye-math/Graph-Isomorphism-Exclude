module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor
public import GIReduce.Bound.Ordinary.Elementary.MixedWeight

@[expose] public section

/-!
# The tensor action of the unrestricted small-slot wreath groups

The saved local maps have a common model for each color. The base
coordinate of a wreath element is indexed by the source of the local
map, whereas the lifted linear map is indexed by its destination.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Layout

open GI.Vector.Coordinates Equiv PiTensorProduct
open scoped TensorProduct

variable {F G X ι : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    (Y : Layout G X ι)

def smallPermutation : Y.ambient →* Perm Y.LocalRow where
  toFun g := g.val.outer.subtypePerm fun x => by rw [Y.color_eq g]
  map_one' := Perm.ext fun _ => rfl
  map_mul' _ _ := Perm.ext fun _ => rfl

def sourceBase (g : Y.ambient) (x : Y.LocalRow) : G := g.val.base (g.val.outer x.val)

theorem sourceBase_mul (g h : Y.ambient) (x : Y.LocalRow) :
    Y.sourceBase (g*h) x = Y.sourceBase g (Y.smallPermutation h x) * Y.sourceBase h x := by
  unfold sourceBase
  rw [Subgroup.coe_mul,Wreath.mul_outer,Wreath.mul_base,Perm.mul_apply,
    Perm.inv_def,Equiv.symm_apply_apply]
  rfl

variable {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module F (U i)]
    (R : ∀ i, Normalized F (Y.locals i) (U i))

def step {i j : ι} (e : i = j) (a : G) (ha : a ∈ Y.locals i) : U i ≃ₗ[F] U j := by
  subst j
  exact (R i).act ⟨a,ha⟩

omit [DecidableEq X] in
theorem step_one {i : ι} (a : G) (ha : a ∈ Y.locals i) (he : a = 1) (v : U i) :
    Y.step R rfl a ha v = v := by
  subst a
  exact (R i).one v

omit [DecidableEq X] in
theorem step_mul {i j k : ι} (e : i = j) (f : j = k)
    {a b c : G} (ha : a ∈ Y.locals i) (hb : b ∈ Y.locals j)
    (hc : c ∈ Y.locals i) (h : c = a*b) :
    ∃ r : Fˣ, ∀ z, Y.step R (e.trans f) c hc z =
      (r : F) • Y.step R f b hb (Y.step R e a ha z) := by
  subst j k c
  exact (R i).act_mul ⟨a,ha⟩ ⟨b,hb⟩

abbrev Small (U : ι → Type) (x : Y.LocalRow) := U (Y.color x.val)

def smallMotion : TensorMotion F (Y.Small U) Y.ambient where
  π := Y.smallPermutation
  lift g x := Y.step R (Y.color_eq g x.val) (Y.sourceBase g x) (Y.local_mem g _)
  one x v := Y.step_one R 1 (Subgroup.one_mem _) rfl (v x)
  mul g h x := by
    obtain ⟨c,hc⟩ := Y.step_mul R (Y.color_eq g (h.val.outer x.val)) (Y.color_eq h x.val)
      (Y.local_mem g _) (Y.local_mem h _) (Y.local_mem (g*h) _) (Y.sourceBase_mul g h x)
    exact ⟨c,fun v => hc (v (Y.smallPermutation (g*h) x))⟩

omit [DecidableEq X] in
theorem step_idle (x y : Y.LocalRow) (e : Y.color y.val = Y.color x.val)
    (a : G) (ha : a ∈ Y.locals (Y.color y.val)) (h : y = x) (he : a = 1)
    (v : ∀ x, Y.Small U x) : Y.step R e a ha (v y) = v x := by
  subst y
  exact Y.step_one R a ha he (v x)

theorem small_idle {I : Finset X} {g : Y.ambient} (hg : g ∈ Y.batch I)
    (x : Y.LocalRow) (hx : x.val ∉ I) (v : ∀ x, Y.Small U x) :
    (Y.smallMotion R).move g v x = v x := by
  obtain ⟨hp,hb⟩ := (within_iff Y.action I _).mp hg _ hx
  refine Y.step_idle R x (Y.smallPermutation g x) (Y.color_eq g x.val)
    (Y.sourceBase g x) (Y.local_mem g _) (Subtype.ext hp) ?_ v
  change g.val.outer x.val = x.val at hp
  unfold sourceBase
  rw [hp]
  exact hb

private theorem small_commute_out {I J : Finset X} (hd : Disjoint I J)
    {g h : Y.ambient} (hg : g ∈ Y.batch I) (hh : h ∈ Y.batch J)
    (x : Y.LocalRow) (hx : x.val ∉ I) (v : ∀ x, Y.Small U x) :
    (Y.smallMotion R).move g ((Y.smallMotion R).move h v) x =
      (Y.smallMotion R).move h ((Y.smallMotion R).move g v) x := by
  have hn : (Y.smallPermutation h x).val ∉ I := by
    intro he
    have h' : h.val.outer (h.val.outer x.val) = h.val.outer x.val :=
      ((within_iff Y.action J _).mp hh _ (Finset.disjoint_left.mp hd he)).1
    change h.val.outer x.val ∈ I at he
    rw [h.val.outer.injective h'] at he
    exact hx he
  rw [Y.small_idle R hg x hx]
  change _ = (Y.smallMotion R).lift h x
    ((Y.smallMotion R).move g v (Y.smallPermutation h x))
  rw [Y.small_idle R hg _ hn]
  rfl

theorem small_commute {I J : Finset X} (hd : Disjoint I J)
    {g h : Y.ambient} (hg : g ∈ Y.batch I) (hh : h ∈ Y.batch J)
    (z : ⨂[F] x, Y.Small U x) :
    (Y.smallMotion R).operator g ((Y.smallMotion R).operator h z) =
      (Y.smallMotion R).operator h ((Y.smallMotion R).operator g z) := by
  refine (Y.smallMotion R).commute (fun v => funext fun x => ?_) z
  by_cases hi : x.val ∈ I
  · exact (Y.small_commute_out R hd.symm hh hg x (Finset.disjoint_left.mp hd hi) v).symm
  exact Y.small_commute_out R hd hg hh x hi v

end GI.Position.Batches.Mixed.Layout
