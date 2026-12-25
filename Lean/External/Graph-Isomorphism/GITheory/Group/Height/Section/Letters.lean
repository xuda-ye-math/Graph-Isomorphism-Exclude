module

public import GITheory.Group.Height.Section.Sign

@[expose] public section

/-!
# A moved letter detects a residual element

Apply the cost obstruction just to the orbit of a moved letter.
A transitive projection that survives at full price contains the
alternating group. Normality and the sign then give a surjection of
the residual onto that simple group.
-/

namespace GI.Height

open Simple Equiv Subgroup RightAction

variable {G X : Type} [Group G] [Finite G] {D : Subgroup G} [D.Normal] {j t : ℕ}

variable (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)

include main estimates

theorem separate_orbit [Fintype X] [DecidableEq X]
    (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (hc : Alternating.price t ≤ j+1) (ha : At (j+1-Alternating.price t) (G ⧸ D))
    (hw : residual j G ≤ D) (f : D →* Perm X) (hs : Nat.card X ≤ t)
    (hp : (ofPerm f.range.subtype).Transitive)
    (x : residual j G) (hx : f (inclusion hw x) ≠ 1) :
    Separated (j+1) x := by
  have hl := residual.obstruction hc ha hw f x hx
  obtain ⟨hy,_,hr⟩ := large_projection main estimates ht h f.range hp hs hl
  have he (w : residual j G) : f (inclusion hw w) ∈ alternatingGroup X := by
    rw [Perm.mem_alternatingGroup]
    by_contra hh
    have hb := residual.obstruction hc ha hw (Perm.sign.comp f) w hh
    have hu := hb.trans (height.le_iff.mpr At.abelian)
    have hn := Alternating.positive ht
    unfold Alternating.price multiplier at hu
    omega
  let p := (f.comp (inclusion hw)).codRestrict (alternatingGroup X) he
  have hn : p x ≠ 1 := fun hh => hx (congrArg Subtype.val hh)
  exact ⟨_,inferInstance,inferInstance,alternatingGroup.isSimpleGroup hy,
    GI.Alternating.perfect hy,p,Sign.survives hw f p (fun _ => rfl) hy hr x hn,
    Sign.pay ht h hc ha hw f p (fun _ => rfl) hy hs,hn⟩

theorem separate_letters [Finite X]
    (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (hc : Alternating.price t ≤ j+1) (ha : At (j+1-Alternating.price t) (G ⧸ D))
    (hw : residual j G ≤ D) (f : D →* Perm X) (hs : Nat.card X ≤ t)
    (x : residual j G) (hx : f (inclusion hw x) ≠ 1) :
    Separated (j+1) x := by
  classical
  obtain ⟨a,ha'⟩ : ∃ a, f (inclusion hw x) a ≠ a := by
    by_contra! he
    exact hx (Perm.ext he)
  let ρ := ofPerm f
  have := Fintype.ofFinite (Orbit.points ρ a)
  apply separate_orbit main estimates ht h hc ha hw (Orbit.project ρ a)
    ((Orbit.bound ρ a).trans hs) (Orbit.transitive ρ a) x
  intro he
  have he' := Orbit.detects ρ a he
  rw [toPerm_ofPerm] at he'
  exact ha' he'

end GI.Height
