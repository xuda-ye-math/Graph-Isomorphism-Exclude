module

public import GITheory.LogSquared.Classical.OrthogonalStep
public import GITheory.LogSquared.Classical.Alternating

@[expose] public section

/-!
# Two-vector parameters use the same geometric inclusion

In characteristic two all three matrix coefficients are pairings
of individual slots. A perpendicular complement in each slot is
therefore perpendicular for the entire central form.
-/

namespace GI.LogSquared.Classical.Twist.Data

variable {G H : Type*} [Group G] [Group H]
    {F X Y : Type} [Field F] [AddCommGroup X] [AddCommGroup Y]
    {i : X →+ Y} {ι : H →* G} {π : H → (X ≃+ X)} {δ : G → (Y ≃+ Y)}
    {b : Alternating F X} {c : Alternating F Y}

def doubleMap (i : X →+ Y) : X × X →+ Y × Y where
  toFun p := (i p.1,i p.2)
  map_add' := by intros; simp
  map_zero' := by simp

def doubleShift (π : H → (X ≃+ X)) (g : H) : X × X ≃+ X × X :=
  (π g).prodCongr (π g)

theorem Inclusion.even (h : Inclusion b.value c.value π δ ι i) :
    Inclusion b.evenForm c.evenForm (doubleShift π) (doubleShift δ) ι (doubleMap i) := by
  constructor
  · intro x y
    simp [Alternating.evenForm,doubleMap,h.pair]
  · intro g x
    exact Prod.ext (h.action g x.1) (h.action g x.2)
  rintro ⟨y,z⟩
  obtain ⟨u,v,rfl,hv,ov⟩ := h.split y
  obtain ⟨r,w,rfl,hw,ow⟩ := h.split z
  refine ⟨(u,r),(v,w),rfl,fun g => Prod.ext (hv g) (hw g),?_⟩
  rintro ⟨a,d⟩
  simp [Alternating.evenForm,doubleMap,(ov a).1,(ov a).2,(ov d).1,
    (ow a).2,(ow d).1,(ow d).2]

omit [Group G] in
theorem Alternating.even_invariant
    (h : ∀ g y z, c.value (δ g y) (δ g z) = c.value y z) (g : G) (u v : Y × Y) :
    c.evenForm (doubleShift δ g u) (doubleShift δ g v) = c.evenForm u v :=
  Prod.ext (h g u.1 v.1) (Prod.ext (h g u.2 v.2) (h g u.2 v.1))

theorem marked_pair (G Y : Type*) [Group G] [MulAction G Y] : Marked G Y (Y × Y) 2 := by
  have hm : Marked G Y Y 1 := fun x => ⟨fun _ => x,fun _ h => h 0⟩
  exact hm.prod hm

end GI.LogSquared.Classical.Twist.Data
