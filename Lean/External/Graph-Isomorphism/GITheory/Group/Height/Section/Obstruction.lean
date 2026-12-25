module

public import GITheory.Group.Height.Budget

@[expose] public section

/-!
# A residual element obstructs every cheaper normal action

If a normal subgroup leaves a quotient of height at most j+1−c,
any image detecting an element of the j-th residual has height at
least c. The residual inside the normal subgroup makes this true even
when the particular map on that subgroup is not equivariant.
-/

namespace GI.Height

open Function Subgroup

variable {G T : Type} [Group G] [Finite G] [Group T] [Finite T]
    {D W : Subgroup G} {j c : ℕ}

def Separated (j : ℕ) {W : Subgroup G} [W.Normal] (x : W) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T) (_ : Group.IsPerfect T)
    (p : W →* T), Surjective p ∧ Paid j p ∧ p x ≠ 1

theorem residual.obstruction [D.Normal] (hc : c ≤ j+1)
    (ha : At (j+1-c) (G ⧸ D)) (hw : residual j G ≤ D)
    (f : D →* T) (x : residual j G) (hx : f (inclusion hw x) ≠ 1) :
    c ≤ height f.range := by
  by_contra! h
  have he : residual j G ≤ lifted (height f.range) D :=
    le ((lifted_bound D ha (height f.range)).mono (by omega))
  have hm : inclusion hw x ∈ residual (height f.range) D :=
    (mem_map_iff_mem D.subtype_injective).mp (he x.property)
  exact hx (MonoidHom.mem_ker.mp
    (kills (f := f) (height.le_iff.mp (le_refl _)) hm))

omit [Finite G] [Finite T] in
theorem inner_surjective [IsSimpleGroup T] [W.Normal]
    (f : D →* MulAut T) (p : W →* T)
    (hf : ∀ d : D, ∀ x : W, f d (p x) = p (MulAut.conjNormal d.val x))
    (hi : Simple.inner T ≤ f.range) (x : W) (hx : p x ≠ 1) :
    Surjective p := by
  have hn : p.range.Normal := by
    constructor
    rintro _ ⟨w,rfl⟩ t
    obtain ⟨d,hd⟩ := hi (show MulAut.conj t ∈ Simple.inner T from ⟨t,rfl⟩)
    exact ⟨_,(hf d w).symm.trans (congrArg (fun a : MulAut T => a (p w)) hd)⟩
  exact MonoidHom.range_eq_top.mp (hn.eq_bot_or_eq_top.resolve_left (fun hb =>
    hx (Subgroup.mem_bot.mp (hb ▸ (show p x ∈ p.range from ⟨x,rfl⟩)))))

end GI.Height

