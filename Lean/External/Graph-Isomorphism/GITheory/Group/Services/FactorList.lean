module

public import GITheory.Group.Services.Factors
public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# A bounded orbit search for the simple direct factors

The full subgroup lattice can be large. Only the orbit of one factor
is searched, using the ambient generators. An upper bound on the order
of the minimal normal subgroup gives a logarithmic iteration bound.
-/

namespace GI

namespace Sift

variable {G X ι : Type*} [Group G] (ρ : RightAction G X) (x : X) [DecidableEq X]
    (s : List G) [Finite ι] (f : ι → X)

theorem reached_bound (hcover : ∀ g ∈ listGroup s, ∃ i, f i = ρ.act x g) (n : ℕ) :
    (reached ρ x s n).card ≤ Nat.card ι := by
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := f))
  intro y hy
  obtain ⟨g, hg, rfl⟩ := (mem_reached _ _ _).mp hy
  obtain ⟨i, hi⟩ := hcover g (stages_inside _ _ _ _ g hg)
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩

theorem reached_complete (hcover : ∀ g ∈ listGroup s, ∃ i, f i = ρ.act x g)
    (n : ℕ) (hn : Nat.card ι ≤ n) {g : G} (hg : g ∈ listGroup s) :
    ρ.act x g ∈ reached ρ x s n := by
  by_contra hmiss
  exact ((reached_bound ρ x s f hcover n).trans hn).not_gt (strict_growth ρ x s hg n hmiss)

end Sift

namespace MinimalNormal

open Simple Sift

variable {G : Type*} [Group G] {M : Subgroup G} [M.Normal]
    {T ι : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

def factorAction (M : Subgroup G) [M.Normal] : RightAction G (Subgroup M) where
  act N g := N.map (MulAut.conjNormal g⁻¹).toMonoidHom
  act_one N := by
    rw [inv_one, map_one]
    exact N.map_id
  act_mul N g h := by
    rw [mul_inv_rev, map_mul, Subgroup.map_map]
    rfl

def factorAt (e : M ≃* (ι → T)) (i : ι) : Subgroup M :=
  (factor T i).map e.symm.toMonoidHom

omit [M.Normal] [Group.IsPerfect T] in
theorem factorAt_injective (e : M ≃* (ι → T)) : Function.Injective (factorAt e) := by
  intro i j he
  exact (factor_le_iff i j).mp
    (Subgroup.map_injective (f := e.symm.toMonoidHom) e.symm.injective he).le

omit [M.Normal] in
theorem factorAt_iff (e : M ≃* (ι → T)) (N : Subgroup M) :
    (∃ i, factorAt e i = N) ↔ ∃ _ : N.Normal, MinimalNormal N := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(supported_normal _).map e.symm.toMonoidHom e.symm.surjective,
      (factor_minimal i).map_equiv e.symm⟩
  · rintro ⟨hn, hN⟩
    have := hn.map e.toMonoidHom e.surjective
    obtain ⟨i, hi⟩ := (minimal_iff_factor _).mp (hN.map_equiv e)
    exact ⟨i, (Subgroup.map_symm_eq_iff_map_eq N).mpr hi⟩

omit [M.Normal] [Group.IsPerfect T] in
theorem factorAt_simple (e : M ≃* (ι → T)) (i : ι) :
    IsSimpleGroup (factorAt e i) :=
  ((e.symm.subgroupMap (factor T i)).symm.trans (factorEquiv T i)).isSimpleGroup

omit [M.Normal] [Group.IsPerfect T] in
theorem factor_count [Finite ι] [Finite T] (e : M ≃* (ι → T)) :
    Nat.card ι ≤ Nat.log 2 (Nat.card M) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.card_congr e.toEquiv, Nat.card_fun]
  exact Nat.pow_le_pow_left (show 2 ≤ Nat.card T from Finite.one_lt_card) _

variable [DecidableEq (Subgroup M)]

def listFactors (N : Subgroup M) (s : List G) (order : ℕ) : List (Subgroup M) :=
  (stages (factorAction M) N s (Nat.log 2 order)).map ((factorAction M).act N)

theorem listFactors_spec [Finite ι] [Finite T] (h : MinimalNormal M)
    (hna : ¬ IsMulCommutative M) {N : Subgroup M} [hn : N.Normal] (hN : MinimalNormal N)
    (s : List G) (hs : listGroup s = ⊤) (order : ℕ) (horder : Nat.card M ≤ order)
    (e : M ≃* (ι → T)) :
    (listFactors N s order).Nodup ∧ (listFactors N s order).length = Nat.card ι ∧
    (listFactors N s order).length ≤ Nat.log 2 order ∧
    ∀ K : Subgroup M, K ∈ listFactors N s order ↔ ∃ i, factorAt e i = K := by
  let ρ := factorAction M
  let n := Nat.log 2 order
  have hcover (g : G) (_ : g ∈ listGroup s) : ∃ i, factorAt e i = ρ.act N g := by
    let d : MulAut M := MulAut.conjNormal g⁻¹
    exact (factorAt_iff e _).mpr ⟨hn.map d.toMonoidHom d.surjective, hN.map_equiv d⟩
  have hle : Nat.card ι ≤ n := (factor_count e).trans (Nat.log_mono_right horder)
  have he (K : Subgroup M) : K ∈ reached ρ N s n ↔ ∃ i, factorAt e i = K := by
    constructor
    · intro hk
      obtain ⟨g, hg, rfl⟩ := (mem_reached _ _ _).mp hk
      exact hcover g (stages_inside _ _ _ _ _ hg)
    · intro hk
      obtain ⟨_, hK⟩ := (factorAt_iff e K).mp hk
      obtain ⟨g, hg⟩ := h.conjugate_factor hna hN hK
      have heq : K = ρ.act N g⁻¹ := by
        change K = N.map (MulAut.conjNormal (g⁻¹)⁻¹).toMonoidHom
        rwa [inv_inv, eq_comm]
      rw [heq]
      exact reached_complete ρ N s _ hcover n hle (hs.symm ▸ Subgroup.mem_top _)
  have hc : (listFactors N s order).length = Nat.card ι := by
    let _ := Fintype.ofFinite ι
    have heq : reached ρ N s n = Finset.univ.image (factorAt e) := by
      ext K
      simp only [he, Finset.mem_image, Finset.mem_univ, true_and]
    change ((stages ρ N s n).map _).length = _
    rw [List.length_map, ← reached_card, heq,
      Finset.card_image_of_injective _ (factorAt_injective e), Finset.card_univ,
      Nat.card_eq_fintype_card]
  refine ⟨stages_nodup _ _ _ _, hc, hc.le.trans hle, ?_⟩
  intro K
  exact List.mem_toFinset.symm.trans (he K)

/-- Start at the first nontrivial term of any chief series of the
minimal normal subgroup, then take the bounded conjugacy orbit. -/
def findFactors (c : ChiefSeries M ⊤) (s : List G) (order : ℕ) : List (Subgroup M) :=
  listFactors (c.first ⊤) s order

theorem findFactors_spec [Finite G] (h : MinimalNormal M) (hna : ¬ IsMulCommutative M)
    (c : ChiefSeries M ⊤) (s : List G) (hs : listGroup s = ⊤)
    (order : ℕ) (horder : Nat.card M ≤ order) :
    (findFactors c s order).Nodup ∧ (findFactors c s order).length ≤ Nat.log 2 order ∧
    (∀ K : Subgroup M, K ∈ findFactors c s order ↔ ∃ _ : K.Normal, MinimalNormal K) ∧
    (∀ K ∈ findFactors c s order, IsSimpleGroup K) := by
  have : Nontrivial M := M.nontrivial_iff_ne_bot.mpr h.nontrivial
  obtain ⟨_, _, hN⟩ := c.find_minimal ⊤ top_ne_bot
  obtain ⟨T, _, _, _, _, ι, _, _, ⟨e⟩⟩ := h.power hna
  obtain ⟨hn, _, hle, hall⟩ := h.listFactors_spec hna hN s hs order horder e
  refine ⟨hn, hle, fun K => (hall K).trans (factorAt_iff e K), ?_⟩
  intro K hk
  obtain ⟨i, rfl⟩ := (hall K).mp hk
  exact factorAt_simple e i

end MinimalNormal

end GI
