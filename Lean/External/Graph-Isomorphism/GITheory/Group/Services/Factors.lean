module

public import GITheory.Group.Services.ListMinimal

@[expose] public section

/-!
# Finding the simple factors of a minimal normal subgroup

The minimal normal subgroups of a power of a nonabelian simple group
are the individual factors. In a nonabelian minimal normal subgroup
of an ambient group these factors form a single conjugacy orbit.
-/

namespace GI

namespace Simple

variable {ι T : Type*} [Group T]

noncomputable def factorEquiv (T : Type*) [Group T] (i : ι) : factor T i ≃* T :=
  let p := (Pi.evalMonoidHom (fun _ : ι => T) i).comp (factor T i).subtype
  MulEquiv.ofBijective p
    ⟨fun x y he => Subtype.ext (factor_ext x.property y.property he),
      fun t => let ⟨g, hg, he⟩ := factor_value i t
               ⟨⟨g, hg⟩, he⟩⟩

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem factor_minimal (i : ι) : MinimalNormal (factor T i) := by
  refine ⟨factor_ne_bot i, ?_⟩
  intro D hd hle
  by_cases he : D = ⊥
  · exact Or.inl he
  have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr he
  obtain ⟨x, hx, hne⟩ := D.exists_ne_one_of_nontrivial
  exact Or.inr (le_antisymm hle (factor_le_of_nontrivial D hx
    (factor_nontrivial_at (hle hx) hne)))

theorem minimal_iff_factor (D : Subgroup (ι → T)) [D.Normal] :
    MinimalNormal D ↔ ∃ i, D = factor T i := by
  constructor
  · intro h
    have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr h.nontrivial
    obtain ⟨x, hx, hne⟩ := D.exists_ne_one_of_nontrivial
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 1 := by
      by_contra! he
      exact hne (funext he)
    exact ⟨i, ((h.minimal _ inferInstance (factor_le_of_nontrivial D hx hi)).resolve_left
      (factor_ne_bot i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact factor_minimal i

end Simple

namespace MinimalNormal

variable {G H : Type*} [Group G] [Group H] {M : Subgroup G} [hm : M.Normal]

theorem map_equiv (h : MinimalNormal M) (e : G ≃* H) :
    let _ := hm.map e.toMonoidHom e.surjective
    MinimalNormal (M.map e.toMonoidHom) := by
  let _ := hm.map e.toMonoidHom e.surjective
  have hinj := Subgroup.map_injective (f := e.toMonoidHom) e.injective
  constructor
  · intro he
    exact h.nontrivial (hinj (he.trans (Subgroup.map_bot e.toMonoidHom).symm))
  · intro K hk hle
    have hkm : K.comap e.toMonoidHom ≤ M := by
      have ht := Subgroup.comap_mono (f := e.toMonoidHom) hle
      rwa [Subgroup.comap_map_eq_self_of_injective e.injective] at ht
    rw [← Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective K]
    rcases h.minimal _ (hk.comap _) hkm with he | he
    · exact Or.inl (by rw [he, Subgroup.map_bot])
    · exact Or.inr (by rw [he])

theorem center_eq_bot (h : MinimalNormal M) (hna : ¬ IsMulCommutative M) :
    Subgroup.center M = ⊥ := by
  have hs := h.minimal _ inferInstance (Subgroup.map_subtype_le (Subgroup.center M))
  apply Subgroup.map_injective M.subtype_injective
  rw [Subgroup.map_bot]
  apply hs.resolve_right
  intro he
  have ht : Subgroup.center M = ⊤ := by
    apply Subgroup.map_injective M.subtype_injective
    rw [Subgroup.map_top, Subgroup.subtype_range, he]
  exact hna (isMulCommutative_iff.mpr fun x y =>
    Subgroup.mem_center_iff.mp (show y ∈ Subgroup.center M from ht.symm ▸ Subgroup.mem_top y) x)

/-- Conjugation by the ambient group reaches every minimal normal
subgroup of the given nonabelian minimal normal subgroup. -/
theorem conjugate_factor (h : MinimalNormal M) (hna : ¬ IsMulCommutative M)
    {N K : Subgroup M} [hn : N.Normal] [K.Normal]
    (hN : MinimalNormal N) (hK : MinimalNormal K) :
    ∃ g : G, N.map (MulAut.conjNormal g).toMonoidHom = K := by
  let D := Subgroup.centralizer (K : Set M)
  have hd : D ≠ ⊤ := by
    intro he
    have hle : K ≤ Subgroup.center M := Subgroup.centralizer_eq_top_iff_subset.mp he
    exact hK.nontrivial (bot_unique (hle.trans (h.center_eq_bot hna).le))
  by_contra! hno
  apply hN.nontrivial
  apply bot_unique
  intro x hx
  have hc : x.val ∈ (D.map M.subtype).normalCore := by
    intro g
    let e : MulAut M := MulAut.conjNormal g
    have := hn.map e.toMonoidHom e.surjective
    have hle : N.map e.toMonoidHom ≤ D :=
      (hN.map_equiv e).distinct_centralize hK (hno g)
    exact ⟨e x, hle ⟨x, hx, rfl⟩, MulAut.conjNormal_apply g x⟩
  rw [h.normalCore_eq_bot D hd, Subgroup.mem_bot] at hc
  exact Subgroup.mem_bot.mpr (Subtype.ext hc)

end MinimalNormal

end GI
