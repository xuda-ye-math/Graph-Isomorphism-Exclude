module

public import GITheory.Group.Height.Alignment.Alternative
public import GITheory.Group.Height.Alignment.Fraction

@[expose] public section

/-!
# Distinguished orbits and pure lifts

A large potential on the main projection forces an almost full orbit.
Minimal normality and the mass of the complementary image supply every
supported lift with that complementary image trivial.
-/

namespace GI.Height.Alignment

open Function Subgroup

variable {G H L : Type} [Group G] [Group H] [Finite H] [Group L] [Finite L]

/-- A minimal normal subgroup in one image too large to be a section
of the other image can be lifted with second coordinate trivial. -/
theorem lift_of_mass {Y : Subgroup H} [Y.Normal] (hy : MinimalNormal Y)
    (f : G →* H) (hf : Surjective f) (g : G →* L) (h : mass g.range < mass Y) :
    Y ≤ g.ker.map f := by
  let K := g.ker.map f
  have : K.Normal := g.normal_ker.map f hf
  apply hy.inf_eq_bot_or_le.resolve_left
  intro he
  let q := QuotientGroup.mk' K
  have hi : Injective (q.comp Y.subtype) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro y hy'
    have hk : y.val ∈ K := (QuotientGroup.eq_one_iff _).mp hy'
    exact mem_bot.mpr (Subtype.ext (mem_bot.mp (he.le (show y.val ∈ Y ⊓ K from
      ⟨y.property,hk⟩))))
  have hk : g.ker ≤ (q.comp f).ker := fun x hx =>
    (QuotientGroup.eq_one_iff _).mpr (mem_map_of_mem _ hx)
  obtain ⟨u,hu,_⟩ := Simple.descend_range g (q.comp f)
    ((QuotientGroup.mk'_surjective _).comp hf) hk
  exact h.not_ge ((mass.injective _ hi).trans (mass.image u hu))

variable {P T I : Type} [Group P] [Finite P] [Group T] [Finite I]
    {F A : Subgroup P} {s t j o : ℕ} {p : I → F →* T}
    {e : T ≃* alternatingGroup (Fin t)} {hw : residual j A ≤ F.comap A.subtype}
    {u : I → Finset (Fin t)}

namespace Independent

variable (h : Independent p e hw s u)

include h

theorem main_upper :
    mass (Main (residual j A)) ≤ Nat.card I * (Alternating.massAt s + 257) := by
  let f := Simple.conjugation h.power
  let v : Main (residual j A) ≃* f.range :=
    (QuotientGroup.quotientMulEquivOfEq (Simple.conjugation_kernel h.power).symm).trans
      (QuotientGroup.quotientKerEquivRange f)
  have h5 : 5 ≤ Nat.card (Fin s) := by
    rw [Nat.card_fin]
    exact (by decide : 5 ≤ 7).trans h.survives.lower
  have := alternatingGroup.isSimpleGroup h5
  have := GI.Alternating.perfect h5
  have hnat : Simple.NaturalAlternating (alternatingGroup (Fin s)) :=
    ⟨s,h.survives.lower,⟨MulEquiv.refl _⟩⟩
  have hb := Proper.automorphisms f.range
  rw [Proper.aut_mass,Proper.alt_outer hnat,Alternating.mass_eq
    ((by decide : 5 ≤ 7).trans h.survives.lower) (MulEquiv.refl (alternatingGroup (Fin s))),
    mul_add] at hb
  rw [mass.congr v,mul_add]
  omega

omit [Finite I] in
theorem main_positive : 0 < mass (Main (residual j A)) := by
  have : Nontrivial (residual j A) :=
    (residual j A).nontrivial_iff_ne_bot.mpr (mt residual.bot.mp h.high)
  exact (mass.pos _).trans_le (main_mass h.centerless)

/-- This also bounds the target of a link with a different full degree. -/
theorem transferred {t' : ℕ} (hd : Nat.card I ≤ o) (hs : s ≤ t')
    (hm : o * Alternating.massAt t' ≤ mass H)
    (hh : height (Main (residual j A)) ≤ height H)
    (hp : potential H ≤ potential (Main (residual j A)) + Real.logb 2 (1 + 1/2^13)) :
    Fraction o (Nat.card I) t' s := by
  have h₁ := ratio_of_potential h.main_positive hh hp
  have h₂ := h.main_upper
  have hpos : 0 < Nat.card I := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,zero_mul] at h₂
    exact h.main_positive.not_ge h₂
  exact ⟨hpos,hd,hs,(Nat.mul_le_mul_left _ hm).trans
    (h₁.trans (Nat.mul_le_mul_left _ h₂))⟩

theorem distinguished (hd : Nat.card I ≤ o) (hm : o * Alternating.massAt t ≤ mass H)
    (hj : j+1 ≤ height H)
    (hp : potential H ≤ potential (Main (residual j A)) + Real.logb 2 (1 + 1/2^13)) :
    Fraction o (Nat.card I) t s :=
  h.transferred hd h.survives.le hm
    (h.full_height.ge.trans ((height.le_iff.mpr h.bounded).trans hj)) hp

theorem pure (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (hb : Fraction o (Nat.card I) t s)
    (f : G →* A) (hf : Surjective f) (g : G →* L)
    (hg : mass g.range ≤ (o-Nat.card I) * (Alternating.massAt t + 257))
    (w : residual j A) : ∃ x : G, g x = 1 ∧ f x = w.val := by
  have : Nonempty I := Nat.card_pos_iff.mp hb.positive |>.1
  have hu := (hg.trans_lt (hb.outside ht hII)).trans_eq h.exact_mass.symm
  exact lift_of_mass h.minimal f hf g hu w.property

theorem pure_assignments (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)
    (hb : Fraction o (Nat.card I) t s) (f : G →* A) (hf : Surjective f) (g : G →* L)
    (hg : mass g.range ≤ (o-Nat.card I) * (Alternating.massAt t + 257))
    (v : I → T) (hv : ∀ i, e (v i) ∈ GI.Alternating.onLetters (u i)) :
    ∃ x : G, g x = 1 ∧ ∃ w : residual j A, f x = w.val ∧ ∀ i, reading p hw i w = v i := by
  obtain ⟨w,he⟩ := h.realize v hv
  obtain ⟨x,hx,hy⟩ := h.pure ht hII hb f hf g hg w
  exact ⟨x,hx,w,hy,he⟩

end Independent

theorem unique_orbit {d₁ d₂ : ℕ} (h₁ : 2047*o < 2048*d₁)
    (h₂ : 2047*o < 2048*d₂) : o < d₁ + d₂ := by omega

end GI.Height.Alignment
