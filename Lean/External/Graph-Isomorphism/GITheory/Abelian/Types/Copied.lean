module

public import GITheory.Abelian.Types.LocalPoints
public import GITheory.Abelian.Types.Surjection

@[expose] public section

/-!
# The copies of the supporting local domains

A synchronized element uses its lift at each source label on exactly
the local points supporting that label. Support transport makes this a
right action. On a fixed target component the pointwise condition only
requires one original supporting part.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    (L : Layer σ ρ H I)

namespace LocalPoints

variable {L} {Q : Type*} [Group Q] [H.Normal] [Finite V]
    (D : L.LocalPoints X) (p : Projection H Q) (hs : Semisimple ρ H)

def forget (z : D.Carrier) : Index ρ H × X := (z.1,z.2.val)

omit [H.Normal] in
theorem forget_injective : Function.Injective D.forget := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  have ha : a = b := congrArg Prod.fst he
  subst b
  exact congrArg (fun t : D.Site a => Sigma.mk a t) (Subtype.ext (congrArg Prod.snd he))

def move (a : Index ρ H) (x : D.Site a) (z : p.synchronized ρ) :
    D.Site ((p.labels ρ).act a (p.outer ρ z)) :=
  ⟨D.points.act x.val (p.row ρ z a),by
    rw [D.moves,← p.row_label]
    exact (L.transport hs a (D.owner x.val) (p.row ρ z a)).mp x.property⟩

def copied : RightAction (p.synchronized ρ) D.Carrier where
  act i z := ⟨_,D.move p hs i.1 i.2 z⟩
  act_one i := D.forget_injective (Prod.ext (by
    change (p.labels ρ).act i.1 (p.outer ρ 1) = _
    rw [map_one,RightAction.act_one]; rfl) (D.points.act_one _))
  act_mul i z w := D.forget_injective (Prod.ext (by
    change (p.labels ρ).act i.1 (p.outer ρ (z*w)) = _
    rw [map_mul,RightAction.act_mul]; rfl) (by
    change D.points.act i.2.val (p.row ρ (z*w) i.1) = _
    rw [p.row_mul,D.points.act_mul]; rfl))

theorem copy_label (i : D.Carrier) (z : p.synchronized ρ) :
    ((D.copied p hs).act i z).1 = (p.labels ρ).act i.1 (p.outer ρ z) := rfl

theorem copy_point (i : D.Carrier) (z : p.synchronized ρ) :
    ((D.copied p hs).act i z).2.val = D.points.act i.2.val (p.row ρ z i.1) := rfl

theorem pointwise_condition [Finite I] (z : p.synchronized ρ) (hz : p.outer ρ z = 1)
    (a : Index ρ H)
    (h : ∀ x : D.Site a, (D.copied p hs).act ⟨a,x⟩ z = ⟨a,x⟩) :
    ∀ v ∈ part a, ρ.act (p.row ρ z a) v = v := by
  have hg := (p.maps_one _).mp ((p.row_top ρ z a).trans hz)
  exact D.fixes_component hs a ⟨_,hg⟩
    (fun x => congrArg (fun i : D.Carrier => (D.forget i).2) (h x))

end LocalPoints

end GI.Abelian.Types.Layer
