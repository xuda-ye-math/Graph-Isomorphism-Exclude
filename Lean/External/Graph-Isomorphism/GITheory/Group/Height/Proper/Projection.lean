module

public import GITheory.Group.Height.Proper.Row
public import GITheory.Group.Height.Section.Action

@[expose] public section

/-!
# The first-stage obstruction on a proper projection

The test below concerns just the automorphisms of a single simple group.
The type I inequality is elementary. For nonalternating type II the
separate reduction to the model and outer solvability assumptions is
the only place in this file using either hypothesis.
-/

namespace GI.Height.Proper

open Function Subgroup Simple

def Cheap (T : Type) [Group T] [Finite T] : Prop :=
  ∀ U : Subgroup (MulAut T), (TypeI T → U ≤ Simple.inner T) → ¬ Simple.inner T ≤ U → height U < price T

variable {P I T : Type} [Group P] [Finite P] [Group T] [Finite T]
    [IsSimpleGroup T] [Group.IsPerfect T] {A F : Subgroup P} [F.Normal] {j : ℕ}

theorem cheap_typeI (ht : TypeI T) : Cheap T :=
  fun U hu => proper_inner ht U (hu ht)

theorem cheap_first (main : CFSG.Factors) (outer : OuterSolvable.{0})
    (ht : TypeI T ∨ ¬ 5 ≤ letters T) : Cheap T := by
  by_cases hi : TypeI T
  · exact cheap_typeI hi
  exact fun U _ => proper_nonalt main outer (ht.resolve_left hi) hi U

/-- Any paid projection detecting the residual of a supplement is already
onto on that residual. A proper automorphism image would be too cheap. -/
theorem residual_onto (h : A ⊔ F = ⊤) (small : Cheap T)
    (p : F →* T) (hp : Surjective p) (ht : Paid (j+1) p)
    (hw : residual j A ≤ F.comap A.subtype)
    (x : residual j A) (hx : p (restrict A.subtype hw x) ≠ 1) :
    Surjective (p.comp (restrict A.subtype hw)) := by
  let k := j+1-price T
  have hk : k ≤ j := by have := price_pos T; unfold k; omega
  have hle : residual j A ≤ residual k A := residual.antitone A hk
  have hd : residual k A ≤ (stabilizer p).comap A.subtype :=
    fun a ha => Controls.mem (D := (residual k A).map A.subtype)
      (p := p) (by
        rintro _ ⟨d,hd,rfl⟩
        exact controls h ht d hd) ⟨a,ha,rfl⟩
  let q := (stabilizer.action hp).comp (restrict A.subtype hd)
  let r := restrict A.subtype hw
  have hq (d : residual k A) (w : residual j A) :
      q d (p (r w)) = p (r (MulAut.conjNormal d.val w)) := by
    rw [show r = _ from rfl,restrict_commute hw]
    exact stabilizer.action_apply hp (restrict A.subtype hd d) (r w)
  have hi : TypeI T → q.range ≤ Simple.inner T := by
    rintro ho _ ⟨d,rfl⟩
    exact (stabilizer.action_inner hp (restrict A.subtype hd d)).mpr
      ((controls h ht d.val d.property).inner ho)
  have he : q (inclusion hle x) = MulAut.conj (p (r x)) := by
    apply MulEquiv.ext
    intro t
    obtain ⟨y,rfl⟩ := hp t
    rw [MulAut.conj_apply,← map_inv,← map_mul,← map_mul]
    exact stabilizer.action_apply hp (restrict A.subtype hd (inclusion hle x)) y
  apply inner_surjective q _ hq _ x hx
  by_contra hm
  have hx' : q (inclusion hle x) ≠ 1 := by
    rw [he]
    exact fun e => hx (conj_injective (e.trans (map_one _).symm))
  exact (residual.obstruction ht.1 (residual.quotient k A) hle q x hx').not_gt
    (small q.range hi hm)

end GI.Height.Proper
