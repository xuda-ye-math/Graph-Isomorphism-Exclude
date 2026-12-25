module

public import GITheory.Group.Height.Bounds

@[expose] public section

/-!
# Transport of residuals and individual simple tests

A surjection maps the residual onto the residual. Tests can be
conjugated in the ambient group and descend whenever their kernel
contains the kernel of the restriction.
-/

namespace GI.Height

open Function Subgroup

variable {G H T : Type} [Group G] [Group H] [Group T] {j : ℕ}
    {F : Subgroup G} [F.Normal] {p : F →* T}

theorem Controls.conjugate (g d : G) (h : Controls p (g*d*g⁻¹)) :
    Controls (p.comp (MulAut.conjNormal g).toMonoidHom) d := by
  have he (x : F) : MulAut.conjNormal g (MulAut.conjNormal d x : F) =
      MulAut.conjNormal (g*d*g⁻¹) (MulAut.conjNormal g x : F) := by
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply,mul_inv_rev,inv_inv]
    group
  constructor
  · intro x hx
    change p (MulAut.conjNormal g (MulAut.conjNormal d x : F)) = 1
    rw [he]
    exact h.kernel _ hx
  intro ht
  obtain ⟨s,hs⟩ := h.inner ht
  refine ⟨s,?_⟩
  intro x
  change p (MulAut.conjNormal g (MulAut.conjNormal d x : F)) =
    s * p (MulAut.conjNormal g x) * s⁻¹
  rw [he,hs]

variable [Finite G]

theorem Paid.conjugate (h : Paid j p) (g : G) :
    Paid j (p.comp (MulAut.conjNormal g).toMonoidHom) := by
  obtain ⟨ht,D,hn,ha,hc⟩ := h
  exact ⟨ht,D,hn,ha,fun d hd => Controls.conjugate g d (hc _ (hn.conj_mem d hd g))⟩

variable [Finite H]

theorem At.map {N : Subgroup G} [hn : N.Normal] (h : At j (G ⧸ N))
    (f : G →* H) (hf : Surjective f) [hm : (N.map f).Normal] :
    At j (H ⧸ N.map f) :=
  h.image (QuotientGroup.map N (N.map f) f (le_comap_map _ _))
    (QuotientGroup.map_surjective_of_surjective _ _ _ (QuotientGroup.mk_surjective.comp hf) _)

theorem residual.map (f : G →* H) (hf : Surjective f) (j : ℕ) :
    (residual j G).map f = residual j H := by
  have := (normal j G).map f hf
  exact le_antisymm (map_le_iff_le_comap.mpr (forward f hf j))
    (le ((quotient j G).map f hf))

theorem Paid.descend (f : G →* H) (hf : Surjective f) [hn : (F.map f).Normal]
    {q : F.map f →* T} (h : Paid j (q.comp (f.subgroupMap F))) : Paid j q := by
  obtain ⟨ht,D,hd,ha,hc⟩ := h
  have := hd.map f hf
  refine ⟨ht,D.map f,inferInstance,ha.map f hf,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact (hc g hg).descend _ (f.subgroupMap_surjective F) (conjugate_map f g)

theorem Witness.pull (f : G →* H) (hf : Surjective f) [hn : (F.map f).Normal]
    (h : Witness j (F.map f)) {q : F.map f →* T}
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] (hq : Surjective q) :
    Paid (j+1) (q.comp (f.subgroupMap F)) :=
  (h.2.2 T q hq).pull hf (le_comap_map _ _)

end GI.Height

