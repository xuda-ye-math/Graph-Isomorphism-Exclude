module

public import GITheory.Group.Height.Peel

@[expose] public section

/-!
# Additivity of every composition-factor weight

Pull a composition series back from a surjective image. The first
isomorphism theorem identifies the same kernel at each successive
step.
-/

namespace GI.Height.Weight

universe u

variable {A : Type*} [AddCommMonoid A] {w : Weight.{u} A}
    {G H T : Type u} [Group G] [Group H] [Group T]

theorem Tally.splice [Finite G] {a : A} (h : w.Tally H a)
    (p : G →* H) (hp : Function.Surjective p) : w.total G = w.total p.ker + a := by
  induction h generalizing G with
  | nil =>
    have ht : p.ker = ⊤ := top_unique fun _ _ => MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    rw [ht,add_zero,w.total_congr Subgroup.topEquiv]
  | @step H K T _ _ _ _ i q hi hq he a _ ih =>
    let e : K ≃* q.ker := (MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr he)
    let f := p.subgroupComap q.ker
    have hf : Function.Surjective f := p.subgroupComap_surjective _ hp
    have hk : f.ker = p.ker.subgroupOf (q.ker.comap p) := by
      ext g
      exact ⟨fun h => congrArg Subtype.val (MonoidHom.mem_ker.mp h),
        fun h => MonoidHom.mem_ker.mpr (Subtype.ext h)⟩
    have heq := ih (e.symm.toMonoidHom.comp f) (e.symm.surjective.comp hf)
    rw [MonoidHom.ker_comp_of_injective f _ e.symm.injective,hk,
      w.total_congr (Subgroup.subgroupOfEquivOfLe (p.ker_le_comap _))] at heq
    obtain ⟨b,hb,hb'⟩ := (w.tally G).peel (q.comp p) (hq.comp hp)
    have hb'' := hb.unique (w.tally (q.ker.comap p))
    rw [hb',hb'',heq,add_assoc]

variable (w) [Finite G]

theorem surjection [Finite H] (p : G →* H) (hp : Function.Surjective p) :
    w.total G = w.total p.ker + w.total H :=
  (w.tally H).splice p hp

theorem quotient (M : Subgroup G) [M.Normal] :
    w.total G = w.total M + w.total (G ⧸ M) := by
  have he := w.surjection _ (QuotientGroup.mk'_surjective M)
  rwa [QuotientGroup.ker_mk'] at he

theorem kernel [Finite H] (p : G →* H) :
    w.total G = w.total p.ker + w.total p.range := by
  have he := w.surjection _ p.rangeRestrict_surjective
  rwa [MonoidHom.ker_rangeRestrict] at he

theorem subgroup [Finite H] (p : G →* H) (hp : Function.Injective p) :
    w.total G = w.total p.range :=
  w.total_congr (MonoidHom.ofInjective hp)

theorem exact_sequence [Finite H] [Finite T] (i : H →* G) (p : G →* T)
    (hi : Function.Injective i) (hp : Function.Surjective p) (he : i.range = p.ker) :
    w.total G = w.total H + w.total T := by
  rw [w.surjection p hp,w.subgroup i hi,he]

theorem prod [Finite H] : w.total (G × H) = w.total G + w.total H := by
  apply w.exact_sequence (MonoidHom.inl G H) (MonoidHom.snd G H)
  · exact fun _ _ h => congrArg Prod.fst h
  · exact fun h => ⟨(1,h),rfl⟩
  ext ⟨g,h⟩
  constructor
  · rintro ⟨_,e⟩
    exact (congrArg Prod.snd e).symm
  exact fun hh => ⟨g,Prod.ext rfl (show h = 1 from hh).symm⟩

end GI.Height.Weight
