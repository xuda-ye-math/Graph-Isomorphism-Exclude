module

public import GIReduce.Bound.Cyclic.Generator
public import GIReduce.Bound.Cyclic.Rows

@[expose] public section

/-!
# A wreath action on the visible cyclic fibers

In an agreeing pair the two outer permutations agree and the local
entries agree modulo A. Consequently the affine permutations in the
visible cyclic groups assemble into a single homomorphism. Comparing
with the diagonal detects equality in the quotient by A^j.
-/

namespace GI.Faithful.TopQuestion

variable {d : ℕ} (t : TopQuestion d)

def matching := equalPairs (t.powerTarget 1) (t.powerTarget 1)

theorem mem_matching (z : t.Source × t.Source) :
    z ∈ t.matching ↔ t.powerTarget 1 z.1 = t.powerTarget 1 z.2 := Iff.rfl

def diagonal : t.matching →* t.matching where
  toFun z := ⟨(z.val.1,z.val.1),rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (j : ℕ) (z : t.matching)

theorem same_outer : z.val.1.outer = z.val.2.outer := by
  have he := congrArg Wreath.outer ((t.mem_matching z.val).mp z.property)
  exact he

theorem local_difference (i : Fin t.q) :
    (t.powerTarget j z.val.1).base i * ((t.powerTarget j z.val.2).base i)⁻¹ ∈ t.J.visible j :=
  TopBase.mem_visible (J := t.J) j (x := z.val.1.base i) (y := z.val.2.base i)
    (congrFun (congrArg Wreath.base ((t.mem_matching z.val).mp z.property)) i)

def projected : t.Source →* Wreath (t.J.powerCover j).denote (Fin t.q) :=
  Wreath.map _ ((t.J.transition j).comp t.J.cover.project)

def affineTarget : t.matching →* Wreath (Equiv.Perm (t.J.visible j)) (Fin t.q) where
  toFun z := ⟨fun i => AffinePair.perm (t.J.visible j) (t.local_difference j z i),z.val.1.outer⟩
  map_one' := by
    apply Wreath.ext
    case outer => rfl
    funext i
    apply Equiv.ext
    intro y
    apply Subtype.ext
    change ((t.projected j) 1).base i * y.val * (((t.projected j) 1).base i)⁻¹ = y.val
    simp
  map_mul' z w := by
    apply Wreath.ext
    case outer => rfl
    funext i
    apply Equiv.ext
    intro y
    apply Subtype.ext
    let a := t.projected j
    change (a (z.val.1 * w.val.1)).base i * y.val * ((a (z.val.2 * w.val.2)).base i)⁻¹ =
      (a z.val.1).base i * ((a w.val.1).base (z.val.1.outer⁻¹ i) * y.val *
        ((a w.val.2).base (z.val.1.outer⁻¹ i))⁻¹) * ((a z.val.2).base i)⁻¹
    have he (g : t.Source) : (a g).outer = g.outer := rfl
    rw [map_mul,map_mul,Wreath.mul_base,Wreath.mul_base,he,he,← t.same_outer z]
    simp only [mul_inv_rev,mul_assoc]

theorem affine_equal :
    t.affineTarget j z = t.affineTarget j (t.diagonal z) ↔
      t.powerTarget j z.val.1 = t.powerTarget j z.val.2 := by
  constructor
  · intro h
    apply Wreath.ext
    case outer => exact t.same_outer z
    funext i
    exact (AffinePair.compare (t.J.visible j) (t.local_difference j z i)).mp
      (congrFun (congrArg Wreath.base h) i)
  intro h
  apply Wreath.ext
  case outer => rfl
  funext i
  exact (AffinePair.compare (t.J.visible j) (t.local_difference j z i)).mpr
    (congrFun (congrArg Wreath.base h) i)

theorem affine_anchor (hj : 0 < j) (i : Fin t.q) :
    (t.affineTarget j z).base i = 1 ↔
      (t.affineTarget j z).base i 1 = 1 ∧
        (t.affineTarget j z).base i (t.J.distinguished j) = t.J.distinguished j :=
  AffinePair.anchored (t.J.visible j) (t.local_difference j z i) _ (t.J.distinguished_spec j hj)

end GI.Faithful.TopQuestion
