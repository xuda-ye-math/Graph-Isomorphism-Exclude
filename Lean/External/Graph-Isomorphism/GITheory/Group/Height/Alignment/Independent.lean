module

public import GITheory.Group.Height.Alignment.Main

@[expose] public section

/-!
# Independent supported coordinates of a high row

All assignments on the supports lift simultaneously to the last residual.
The quotient by that residual has smaller height. The main quotient has
the full height, so only the mass ratio enters its potential comparison.
-/

namespace GI.Height.Alignment

open Function Subgroup

variable {P T I : Type} [Group P] [Finite P] [Group T] [Finite I]
    {F A : Subgroup P} {t j s : ℕ} {p : I → F →* T}
    {e : T ≃* alternatingGroup (Fin t)} {hw : residual j A ≤ F.comap A.subtype}
    {u : I → Finset (Fin t)}

structure Independent (p : I → F →* T) (e : T ≃* alternatingGroup (Fin t))
    (hw : residual j A ≤ F.comap A.subtype) (s : ℕ) (u : I → Finset (Fin t)) :
    Prop extends Supports p e hw s u where
  row : Proper.Row toSupports.project
  bounded : At (j+1) A
  high : ¬ At j A
  size : mass A ≤ Nat.card I * (Alternating.massAt t + 257)

namespace Independent

variable (h : Independent p e hw s u)

include h

omit [Finite I] in
theorem five : 5 ≤ Nat.card (Fin s) := by
  rw [Nat.card_fin]
  exact (by decide : 5 ≤ 7).trans h.survives.lower

noncomputable def power : residual j A ≃* (I → alternatingGroup (Fin s)) := by
  have := alternatingGroup.isSimpleGroup h.five
  have := GI.Alternating.perfect h.five
  exact h.row.equiv

theorem realize (g : I → T) (hg : ∀ i, e (g i) ∈ GI.Alternating.onLetters (u i)) :
    ∃ w : residual j A, ∀ i, reading p hw i w = g i := by
  have hm (i : I) : g i ∈ (reading p hw i).range := by
    apply (mem_map_iff_mem (f := e.toMonoidHom) e.injective).mp
    rw [h.image]
    exact hg i
  let y i := h.toSupports.equiv i ⟨g i,hm i⟩
  refine ⟨h.power.symm y,fun i => ?_⟩
  have he : h.toSupports.project i (h.power.symm y) = y i :=
    congrFun (h.power.apply_symm_apply y) i
  exact congrArg (fun z : (reading p hw i).range => z.val) ((h.toSupports.equiv i).injective he)

theorem exact_mass : mass (residual j A) = Nat.card I * Alternating.massAt s := by
  have := alternatingGroup.isSimpleGroup h.five
  rw [mass.congr h.power,mass.power,Alternating.mass_eq
    ((by decide : 5 ≤ 7).trans h.survives.lower) (MulEquiv.refl (alternatingGroup (Fin s)))]

omit [Finite I] in
theorem centerless : center (residual j A) = ⊥ := by
  have := alternatingGroup.isSimpleGroup h.five
  have := GI.Alternating.perfect h.five
  apply bot_unique
  intro w hw'
  apply mem_bot.mpr
  apply h.row.separate
  intro i
  rw [← Subgroup.mem_bot,← Simple.center_bot,mem_center_iff]
  intro y
  obtain ⟨z,rfl⟩ := h.row.onto i y
  rw [← map_mul,← map_mul,mem_center_iff.mp hw' z]

theorem minimal [Nonempty I] : MinimalNormal (residual j A) := by
  have := alternatingGroup.isSimpleGroup h.five
  have := GI.Alternating.perfect h.five
  exact h.row.minimal

theorem main_minimal [Nonempty I] : MinimalNormal (innerImage (residual j A)) :=
  inner_minimal h.minimal h.centerless

theorem main_unique [Nonempty I] (N : Subgroup (Main (residual j A))) [N.Normal]
    (hn : MinimalNormal N) : innerImage (residual j A) = N :=
  inner_unique h.minimal h.centerless N hn

omit [Finite I] in
theorem faithful (x : A) (hm : mainMap (residual j A) x = 1)
    (hq : QuotientGroup.mk' (residual j A) x = 1) : x = 1 :=
  joint h.centerless x hm hq

omit [Finite I] in
theorem full_height : height A = height (Main (residual j A)) :=
  main_height h.bounded h.high h.centerless

theorem residual_bound (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) :
    height (A ⧸ residual j A) ≤ j ∧
    mass (A ⧸ residual j A) ≤ Nat.card I * (256 * (t-s) + 257) := by
  have hs := h.size
  rw [mass.quotient (residual j A),h.exact_mass,h.survives.toNear.remaining ht hII,mul_add] at hs
  exact ⟨height.le_iff.mpr (residual.quotient _ _),Nat.le_of_add_le_add_left hs⟩

theorem ratio (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) :
    524288 * mass A ≤ 524289 * mass (Main (residual j A)) := by
  have hl := main_mass h.centerless
  rw [h.exact_mass] at hl
  exact (Nat.mul_le_mul_left _ h.size).trans ((h.survives.toNear.scale ht hII _).trans
    (Nat.mul_le_mul_left _ hl))

theorem unselected_drop (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)
    (hn : Nontrivial A) {Φ : ℝ} (hp : potential (Main (residual j A)) + 1/32 ≤ Φ) :
    potential A + 1/64 ≤ Φ :=
  unselected hn h.full_height.le (by have := h.ratio ht hII; omega) hp

theorem common_drop (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)
    (hn : Nontrivial A) {Φ : ℝ}
    (hp : potential (Main (residual j A)) + Real.logb 2 (1 + 1/2^13) ≤ Φ) :
    potential A + 1/2^15 ≤ Φ :=
  undistinguished hn h.full_height.le (h.ratio ht hII) hp

end Independent
end GI.Height.Alignment
