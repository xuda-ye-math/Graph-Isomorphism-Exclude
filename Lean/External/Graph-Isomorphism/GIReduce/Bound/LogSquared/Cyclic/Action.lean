module

public import GITheory.Bound.LogSquared.Cyclic.Layer
public import GIReduce.Bound.Cyclic.Rows

@[expose] public section

/-!
# The identity string on a prime layer

The action on pairs already matched at level m moves a row and acts
affinely inside it. There is one marked point in each row. Preserving
that mark says precisely that the two lifts agree at level m*p.
-/

namespace GI.LogSquared.Cyclic
open GI.Faithful

variable {d : ℕ} (t : TopQuestion d) (m p : ℕ)

def aligned := equalPairs (t.powerTarget m) (t.powerTarget m)

theorem agrees (z : aligned t m) :
    t.powerTarget m z.val.1 = t.powerTarget m z.val.2 := z.property

theorem outer (z : aligned t m) : z.val.1.outer = z.val.2.outer := by
  have h := congrArg Wreath.outer (agrees t m z)
  exact h

def image : t.Source →* Wreath (t.J.powerCover (m*p)).denote (Fin t.q) :=
  Wreath.map _ ((t.J.transition (m*p)).comp t.J.cover.project)

theorem local_mem (z : aligned t m) (i : Fin t.q) :
    (image t m p z.val.1).base i * ((image t m p z.val.2).base i)⁻¹ ∈
      layer t.J m p :=
  difference t.J m p (x := z.val.1.base i) (y := z.val.2.base i)
    (congrFun (congrArg Wreath.base (agrees t m z)) i)

def move : aligned t m →* Wreath (Equiv.Perm (layer t.J m p)) (Fin t.q) where
  toFun z := ⟨fun i => AffinePair.perm _ (local_mem t m p z i),z.val.1.outer⟩
  map_one' := by
    refine Wreath.ext (funext fun i => ?_) rfl
    apply Equiv.ext
    intro y
    apply Subtype.ext
    change (image t m p 1).base i * y.val * ((image t m p 1).base i)⁻¹ = y.val
    simp
  map_mul' z w := by
    refine Wreath.ext (funext fun i => ?_) rfl
    apply Equiv.ext
    intro y
    apply Subtype.ext
    let a := image t m p
    change (a (z.val.1*w.val.1)).base i * y.val * ((a (z.val.2*w.val.2)).base i)⁻¹ =
      (a z.val.1).base i * ((a w.val.1).base (z.val.1.outer⁻¹ i) * y.val *
        ((a w.val.2).base (z.val.1.outer⁻¹ i))⁻¹) * ((a z.val.2).base i)⁻¹
    have he (g : t.Source) : (a g).outer = g.outer := rfl
    rw [map_mul,map_mul,Wreath.mul_base,Wreath.mul_base,he,he,← outer t m z]
    simp only [mul_inv_rev,mul_assoc]

abbrev Space := Fin t.q × layer t.J m p

def action : RightAction (aligned t m) (Space t m p) :=
  (Wreath.action (Fin t.q) (RightAction.ofPerm (MonoidHom.id _))).comap (move t m p)

def marked (x : Space t m p) := x.2 = 1

theorem preserves (z : aligned t m) :
    (∀ x, marked t m p ((action t m p).act x z) ↔ marked t m p x) ↔
      t.powerTarget (m*p) z.val.1 = t.powerTarget (m*p) z.val.2 := by
  change _ ↔ image t m p z.val.1 = image t m p z.val.2
  have he (i : Fin t.q) (y : layer t.J m p) :
      marked t m p ((action t m p).act (i,y) z) ↔ y = (move t m p z).base i 1 :=
    Equiv.Perm.inv_eq_iff_eq
  constructor
  · intro h
    refine Wreath.ext (funext fun i => ?_) (outer t m z)
    exact (AffinePair.fixes_one _ (local_mem t m p z i)).mp
      ((he i 1).mp ((h (i,1)).mpr rfl)).symm
  · intro h x
    have hi : (move t m p z).base x.1 1 = 1 :=
      (AffinePair.fixes_one _ (local_mem t m p z x.1)).mpr (congrFun (congrArg Wreath.base h) x.1)
    exact (he x.1 x.2).trans (by rw [hi]; rfl)

theorem size (hp : p.Prime) : Nat.card (Space t m p) ≤ d^2 := by
  rw [Space,Nat.card_prod,Nat.card_fin,sq]
  exact Nat.mul_le_mul t.short ((order t.J m p hp).trans (max_le (t.positive.trans t.short) le_rfl))

end GI.LogSquared.Cyclic
