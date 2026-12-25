module

public import GIReduce.Bound.Height.Normalize.Close

@[expose] public section

/-!
# Row witnesses under a common right translation

Rows are indexed at the source. Right translation by the retained
representative therefore changes the source row by the induced
permutation of its top. The argument also works when a row is empty.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (z : GeneratorCoset (A.Product B)) (u : Perm n)

theorem equal_difference {p : A.Product B} (hp : p ∈ A.equality B u)
    (hz : z.rep ∈ A.equality B u) :
    A.leftMap B (p*z.rep⁻¹) = A.rightMap B (p*z.rep⁻¹) := by
  apply Subtype.ext
  apply Prod.ext
  · change A.projection.read (p.1*z.rep.1⁻¹) = B.projection.read (p.2*z.rep.2⁻¹)
    rw [map_mul,map_mul,map_inv,map_inv,hp.1,hz.1]
  change A.projection.value (p.1*z.rep.1⁻¹) = B.projection.value (p.2*z.rep.2⁻¹)
  rw [map_mul,map_mul,map_inv,map_inv,hp.2,hz.2,mul_inv_rev]
  group

theorem translated_top (p q : A.Product B) :
    B.projection.read (p*z.rep).2 = B.projection.read (q*z.rep).2 ↔
      B.projection.read p.2 = B.projection.read q.2 := by
  rw [Prod.snd_mul,Prod.snd_mul,map_mul,map_mul,mul_left_inj]

theorem translated_row (p q : A.Product B) (i : Fin k) :
    (∀ y, x.P.owner y = i →
      B.projection.value (p*z.rep).2 y = B.projection.value (q*z.rep).2 y) ↔
    ∀ y, x.P.owner y = x.P.rows (B.projection.read z.rep.2) i →
      B.projection.value p.2 y = B.projection.value q.2 y := by
  have hm (y : Fin n) : x.P.owner (B.projection.value z.rep.2 y) =
      x.P.rows (B.projection.read z.rep.2) (x.P.owner y) := B.projection.value_moves _ _
  simp only [Prod.snd_mul,map_mul,Equiv.Perm.mul_apply]
  constructor
  · intro h y hy
    obtain ⟨w,rfl⟩ := (B.projection.value z.rep.2).surjective y
    exact h w ((x.P.rows _).injective ((hm w).symm.trans hy))
  exact fun h y hy => h _ ((hm y).trans (congrArg _ hy))

end GI.Faithful.Linked.Presented.Side
