module

public import GITheory.Group.Height.Primitive.Projection
public import GITheory.Group.Height.Section.Obstruction

@[expose] public section

/-!
# Passing a surviving alternating action to the next witness

The sign vanishes on the residual. If the smaller alternating group is
of type I, the three-unit price gap pays for one additional residual
step on the entire controlling subgroup.
-/

namespace GI.Height

open Simple Equiv Subgroup Function

variable {G X : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    {D W : Subgroup G} [D.Normal] [W.Normal] {j t : ℕ}

namespace Sign

omit [Finite G] [D.Normal] in
theorem commute (hw : W ≤ D) (f : D →* Perm X) (p : W →* alternatingGroup X)
    (hp : ∀ x, (p x).val = f (inclusion hw x)) (d : D) (w : W) :
    MulAut.conjNormal (f d) (p w) = p (MulAut.conjNormal d.val w) := by
  apply Subtype.ext
  rw [MulAut.conjNormal_apply,hp,hp,← map_inv,← map_mul,← map_mul]
  rfl

omit [Finite G] [D.Normal] in
theorem survives (hw : W ≤ D) (f : D →* Perm X) (p : W →* alternatingGroup X)
    (hp : ∀ x, (p x).val = f (inclusion hw x)) (hs : 5 ≤ Nat.card X)
    (hr : alternatingGroup X ≤ f.range) (x : W) (hx : p x ≠ 1) :
    Surjective p := by
  have := alternatingGroup.isSimpleGroup hs
  apply inner_surjective ((MulAut.conjNormal (H := alternatingGroup X)).comp f) p
    (commute hw f p hp) _ x hx
  rintro _ ⟨g,rfl⟩
  obtain ⟨d,hd⟩ := hr g.property
  exact ⟨d,by rw [MonoidHom.comp_apply,hd,MulAut.conjNormal_val]⟩

omit [Finite G] [D.Normal] in
theorem controls (hw : W ≤ D) (f : D →* Perm X) (p : W →* alternatingGroup X)
    (hp : ∀ x, (p x).val = f (inclusion hw x))
    (d : D) (hd : TypeI (alternatingGroup X) → f d ∈ alternatingGroup X) :
    Controls p d.val := by
  constructor
  · intro w he
    rw [← commute hw f p hp,he,map_one]
  intro hi
  let g : alternatingGroup X := ⟨f d,hd hi⟩
  refine ⟨g,fun w => ?_⟩
  rw [← commute hw f p hp]
  rfl

theorem pay (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (hc : Alternating.price t ≤ j+1) (ha : At (j+1-Alternating.price t) (G ⧸ D))
    (hw : W ≤ D) (f : D →* Perm X) (p : W →* alternatingGroup X)
    (hp : ∀ x, (p x).val = f (inclusion hw x)) (hs : 5 ≤ Nat.card X) (hu : Nat.card X ≤ t) :
    Paid (j+1) p := by
  have he := price_alt hs (Finite.equivFin X).altCongrHom
  have hm := Alternating.price_mono (show 2 ≤ Nat.card X by omega) hu
  by_cases hi : TypeI (alternatingGroup X)
  · have hy := (typeI_alt hs (Finite.equivFin X).altCongrHom).mp hi
    have hl : Nat.card X < t := lt_of_le_of_ne hu (by intro hx; rw [hx] at hy; exact h hy)
    have hg := Alternating.price_gap ht h (show 2 ≤ Nat.card X by omega) hl (.inl hy)
    unfold multiplier at hg
    refine ⟨by omega,residual.lifted 1 D,inferInstance,
      (residual.lifted_bound D ha 1).mono (by omega),?_⟩
    rintro _ ⟨d,hd,rfl⟩
    apply controls hw f p hp d
    intro _
    exact Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp
      (residual.kills (f := Perm.sign.comp f) At.abelian hd))
  exact ⟨by omega,D,inferInstance,ha.mono (by omega),fun d hd =>
    controls hw f p hp ⟨d,hd⟩ fun ht => (hi ht).elim⟩

end Sign

end GI.Height

