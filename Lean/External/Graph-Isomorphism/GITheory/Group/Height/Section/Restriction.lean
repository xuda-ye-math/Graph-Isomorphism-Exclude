module

public import GITheory.Group.Height.Section.Action

@[expose] public section

/-!
# Restricting a simple test through an arbitrary homomorphism

The image of the smaller controlling residual preserves the old
kernel. Its induced automorphism agrees with inner conjugation on
the source layer, regardless of whether the restricted simple map
is still onto.
-/

namespace GI.Height

open Function Subgroup Simple

variable {G H T : Type} [Group G] [Finite G] [Group H] [Finite H]
    [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {j : ℕ}

theorem separate_restriction
    (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (f : H →* G) (ih : ∀ k ≤ j, residual k H ≤ (residual k G).comap f)
    (p : residual j G →* T) (hp : Surjective p) (hh : Paid (j+1) p)
    (x : residual j H) (hx : p (restrict f (ih j le_rfl) x) ≠ 1) :
    Separated (j+1) x := by
  obtain ⟨hb,hc⟩ := paid_iff.mp hh
  let k := j+1-price T
  have hk : k ≤ j := by have := price_pos T; unfold k; omega
  have hw := residual.antitone H hk
  have hd : residual k H ≤ (stabilizer p).comap f :=
    fun _ hg => Controls.mem hc (ih k hk hg)
  let q := (stabilizer.action hp).comp (restrict f hd)
  let r := restrict f (ih j le_rfl)
  have hq (d : residual k H) (w : residual j H) :
      q d (p (r w)) = p (r (MulAut.conjNormal d.val w)) := by
    rw [show r = _ from rfl,restrict_commute (ih j le_rfl)]
    exact stabilizer.action_apply hp (restrict f hd d) (r w)
  have hi : TypeI T → q.range ≤ inner T := by
    rintro h _ ⟨d,rfl⟩
    exact (stabilizer.action_inner hp (restrict f hd d)).mpr
      ((hc _ (ih k hk d.property)).inner h)
  have he (w : residual j H) : q (inclusion hw w) = MulAut.conj (p (r w)) := by
    apply MulEquiv.ext
    intro t
    obtain ⟨y,rfl⟩ := hp t
    rw [MulAut.conj_apply,← map_inv,← map_mul,← map_mul]
    exact stabilizer.action_apply hp (restrict f hd (inclusion hw w)) y
  exact separate_action main estimates hb (residual.quotient _ H) hw q (p.comp r)
    hi hq he x hx

end GI.Height
