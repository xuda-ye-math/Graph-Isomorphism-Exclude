module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Entry
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Rows
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Movement
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Root stabilizers and equivariant deck projections for synchronization trees

For any transitive `Demand A`, the base leaf `A.first` determines the leaf
stabilizer `K₀ = leafStab A` and the center stabilizer `H₀ = centerStab A`
with `K₀ ≤ H₀`. Compressing the Schreier stabilizer and center-fiber
transporters produces generator lists of length at most `s^2`. For nested
coset decks `D₁.J ≤ D₂.J` built from `Deck.build`, the base row `0` has
representative `1`, yielding an equivariant child-to-parent projection whose
fibers partition and cover the underlying leaf subsets identically.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches GI.Sift Ideals Aggregate

section DeckBase

variable {G : Type} [Group G]

/-- Canonical base row `0` of any nonempty coset deck. -/
def deckBase (D : Deck G) : D.Index :=
  ⟨0, List.length_pos_of_mem (D.complete (QuotientGroup.mk 1))⟩

/-- A deck has unit base when row `0` is represented by `1 : G`. -/
def UnitBase (D : Deck G) : Prop :=
  D.rep (deckBase D) = 1

theorem build_unitBase [Finite G] (l : List G) (hl : listGroup l = ⊤)
    (J : Subgroup G) (g : List G) (hg : listGroup g = J) (b : ℕ) (hb : J.index ≤ b) :
    UnitBase (Deck.build l hl J g hg b hb) := by
  classical
  unfold UnitBase Deck.rep Deck.build deckBase
  obtain ⟨t, ht⟩ := Sift.stages_head (cosets J) (QuotientGroup.mk 1) l b
  have hget : (Sift.stages (cosets J) (QuotientGroup.mk 1) l b)[0]'(by
      rw [ht]; exact Nat.zero_lt_succ _) = 1 := by
    simp only [ht, List.getElem_cons_zero]
  exact hget

theorem atRow_base {D : Deck G} (h0 : UnitBase D) :
    D.roster.atRow (deckBase D) = QuotientGroup.mk 1 := by
  rw [← D.rep_eq, h0, atCoset, (cosets D.J).act_one]

theorem stabilizer_base {D : Deck G} (h0 : UnitBase D) :
    D.action.stabilizer (deckBase D) = D.J := by
  ext g
  change D.action.act (deckBase D) g = deckBase D ↔ g ∈ D.J
  rw [D.move_iff, h0, one_mul, inv_one, mul_one]

theorem act_base_rep {D : Deck G} (h0 : UnitBase D) (i : D.Index) :
    D.action.act (deckBase D) (D.rep i) = i := by
  rw [D.move_iff, h0, one_mul, mul_inv_cancel]
  exact D.J.one_mem

/-- Equivariant child-to-parent projection from a finer deck `D₁` to a coarser deck `D₂`. -/
def proj (D₁ D₂ : Deck G) (j : D₁.Index) : D₂.Index :=
  D₁.origin D₂.action (deckBase D₂) j

theorem proj_equivariant {D₁ D₂ : Deck G} (h0₂ : UnitBase D₂) (hsub : D₁.J ≤ D₂.J)
    (j : D₁.Index) (g : G) :
    proj D₁ D₂ (D₁.action.act j g) = D₂.action.act (proj D₁ D₂ j) g :=
  D₁.origin_move D₂.action (deckBase D₂) (hsub.trans (stabilizer_base h0₂).ge) j g

theorem proj_base {D₁ D₂ : Deck G} (h0₁ : UnitBase D₁) :
    proj D₁ D₂ (deckBase D₁) = deckBase D₂ := by
  change D₂.action.act (deckBase D₂) (D₁.rep (deckBase D₁)) = deckBase D₂
  rw [h0₁, D₂.action.act_one]

theorem proj_eq_iff {D₁ D₂ : Deck G} (h0₂ : UnitBase D₂) (z : D₁.Index) (y : D₂.Index) :
    proj D₁ D₂ z = y ↔ D₁.rep z * (D₂.rep y)⁻¹ ∈ D₂.J := by
  change D₂.action.act (deckBase D₂) (D₁.rep z) = y ↔ _
  rw [D₂.move_iff, h0₂, one_mul]

theorem proj_surjective {D₁ D₂ : Deck G} (h0₁ : UnitBase D₁) (h0₂ : UnitBase D₂)
    (hsub : D₁.J ≤ D₂.J) : Function.Surjective (proj D₁ D₂) := by
  intro y
  refine ⟨D₁.action.act (deckBase D₁) (D₂.rep y), ?_⟩
  rw [proj_equivariant h0₂ hsub, proj_base h0₁, act_base_rep h0₂]

theorem proj_fiber_eq_subset {D₁ D₂ : Deck G} (h0₁ : UnitBase D₁) (h0₂ : UnitBase D₂)
    (hsub : D₁.J ≤ D₂.J) (y : D₂.Index) :
    {z : D₁.Index | proj D₁ D₂ z = y} = D₂.subset D₁.action (deckBase D₁) y := by
  classical
  ext z
  simp only [Set.mem_ofPred_eq, Deck.subset, fiber]
  constructor
  · intro hz
    refine ⟨D₁.rep z, ?_, act_base_rep h0₁ z⟩
    rw [← D₂.rep_eq]
    exact (cosets_iff D₂.J _ _).mpr ((proj_eq_iff h0₂ z y).mp hz)
  · rintro ⟨g, hg, rfl⟩
    rw [proj_equivariant h0₂ hsub, proj_base h0₁]
    rw [← D₂.roster.injective.eq_iff, D₂.roster.equivariant, atRow_base h0₂]
    exact hg

theorem proj_fiber_ncard {D₁ D₂ : Deck G} (h0₁ : UnitBase D₁) (h0₂ : UnitBase D₂)
    (hsub : D₁.J ≤ D₂.J) (y : D₂.Index) :
    {z : D₁.Index | proj D₁ D₂ z = y}.ncard = D₁.J.relIndex D₂.J := by
  rw [proj_fiber_eq_subset h0₁ h0₂ hsub, D₂.subset_size, stabilizer_base h0₁]

theorem proj_subset_union {X : Type} (ρ : RightAction G X) (x₀ : X)
    {D₁ D₂ : Deck G} (h0₂ : UnitBase D₂) (hsub : D₁.J ≤ D₂.J) (y : D₂.Index) :
    (⋃ z ∈ {z : D₁.Index | proj D₁ D₂ z = y}, D₁.subset ρ x₀ z) = D₂.subset ρ x₀ y := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨z, hz, g, hg, rfl⟩
    refine ⟨g, ?_, rfl⟩
    have h1 : g * (D₁.rep z)⁻¹ ∈ D₁.J := by
      rw [← D₁.rep_eq] at hg
      exact (cosets_iff D₁.J g (D₁.rep z)).mp hg
    have h2 : D₁.rep z * (D₂.rep y)⁻¹ ∈ D₂.J := (proj_eq_iff h0₂ z y).mp hz
    rw [← D₂.rep_eq]
    apply (cosets_iff D₂.J g (D₂.rep y)).mpr
    have hmul := D₂.J.mul_mem (hsub h1) h2
    simpa only [mul_assoc, inv_mul_cancel_left] using hmul
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨z, hz⟩ := D₁.bijective.2 (atCoset D₁.J g)
    refine ⟨z, ?_, g, hz.symm, rfl⟩
    have h1 : D₁.rep z * g⁻¹ ∈ D₁.J := by
      have hcos : atCoset D₁.J (D₁.rep z) = atCoset D₁.J g := (D₁.rep_eq z).trans hz
      exact (cosets_iff D₁.J (D₁.rep z) g).mp hcos
    have h2 : g * (D₂.rep y)⁻¹ ∈ D₂.J := by
      rw [← D₂.rep_eq] at hg
      exact (cosets_iff D₂.J g (D₂.rep y)).mp hg
    apply (proj_eq_iff h0₂ z y).mpr
    have hmul := D₂.J.mul_mem (hsub h1) h2
    simpa only [mul_assoc, inv_mul_cancel_left] using hmul

end DeckBase

section RootDemand

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} (A : Demand P R x y d)

/-- Base leaf stabilizer `K₀ = A.action.stabilizer A.first`. -/
abbrev leafStab : Subgroup G := A.action.stabilizer A.first

/-- Base center stabilizer `H₀ = labels.stabilizer (A.c A.first)`. -/
abbrev centerStab : Subgroup G := (vertex P R d).labels.stabilizer (A.c A.first)

theorem leafStab_le_centerStab : leafStab A ≤ centerStab A :=
  stabilizer_le A.action A.first (vertex P R d).labels A.c A.rules.equivariance

theorem leafStab_index : (leafStab A).index = A.n := by
  let := MulAction.compHom A.Index A.action.toPerm
  have he : leafStab A = MulAction.stabilizer G A.first := by
    ext g
    exact A.action.act_eq_iff A.first A.first g
  have ho : MulAction.orbit G A.first = Set.univ := by
    ext i
    simp only [Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := A.trans A.first i
    exact ⟨g⁻¹, A.action.inv_toPerm_apply g A.first⟩
  rw [he, MulAction.index_stabilizer, ho, Set.ncard_univ, Nat.card_fin]

open Classical in
theorem rootIncidence_eq :
    (∑ i : A.Index, if A.c i = A.c A.first then 1 else 0) =
      (leafStab A).relIndex (centerStab A) := by
  have e : (↑(Finset.univ.filter (fun i : A.Index => A.c i = A.c A.first)) : Set A.Index) =
      orbit A.action A.first (centerStab A) := by
    ext i
    rw [Finset.mem_coe, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    obtain ⟨g, rfl⟩ := A.trans A.first i
    constructor
    · intro h
      refine ⟨g, ?_, rfl⟩
      change (vertex P R d).labels.act (A.c A.first) g = A.c A.first
      rw [← A.rules.equivariance]
      exact h
    · rintro ⟨k, hk, heq⟩
      rw [← heq, A.rules.equivariance]
      exact hk
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_coe_finset, e, orbit_size]
  rfl

theorem rootCenters_mul_incidence :
    (centerStab A).index * (leafStab A).relIndex (centerStab A) = A.n := by
  rw [mul_comm, Subgroup.relIndex_mul_index (leafStab_le_centerStab A), leafStab_index]

theorem rootCenters_eq :
    A.n / (leafStab A).relIndex (centerStab A) = (centerStab A).index := by
  have hpos : 0 < (leafStab A).relIndex (centerStab A) :=
    Nat.pos_of_mul_pos_left (rootCenters_mul_incidence A ▸ A.pos)
  rw [← rootCenters_mul_incidence A, Nat.mul_div_cancel _ hpos]

/-- Center attached to row `j` of a deck `D` whose subgroup lies inside `centerStab A`. -/
def deckCenter (D : Deck G) (j : D.Index) : (vertex P R d).Center :=
  D.origin (vertex P R d).labels (A.c A.first) j

theorem deckCenter_equivariant {D : Deck G} (hJ : D.J ≤ centerStab A) (j : D.Index) (g : G) :
    deckCenter A D (D.action.act j g) = (vertex P R d).labels.act (deckCenter A D j) g :=
  D.origin_move (vertex P R d).labels (A.c A.first) hJ j g

theorem deckCenter_subset {D : Deck G} (hJ : D.J ≤ centerStab A) (j : D.Index) {z : A.Index}
    (hz : z ∈ D.subset A.action A.first j) : A.c z = deckCenter A D j := by
  rw [deckCenter, D.origin_eq _ _ hJ]
  exact same_parent A.action A.first D.J (vertex P R d).labels A.c A.rules.equivariance hJ hz

theorem deckCenter_proj {D₁ D₂ : Deck G} (h0₂ : UnitBase D₂)
    (hJ₂ : D₂.J ≤ centerStab A) (z : D₁.Index) :
    deckCenter A D₁ z = deckCenter A D₂ (proj D₁ D₂ z) := by
  change (vertex P R d).labels.act (A.c A.first) (D₁.rep z) =
    (vertex P R d).labels.act (A.c A.first) (D₂.rep (proj D₁ D₂ z))
  have hmem : D₁.rep z * (D₂.rep (proj D₁ D₂ z))⁻¹ ∈ centerStab A :=
    hJ₂ ((proj_eq_iff h0₂ z (proj D₁ D₂ z)).mp rfl)
  have hfix : (vertex P R d).labels.act (A.c A.first) (D₁.rep z * (D₂.rep (proj D₁ D₂ z))⁻¹) =
      A.c A.first := hmem
  have he := congrArg (fun c => (vertex P R d).labels.act c (D₂.rep (proj D₁ D₂ z))) hfix
  simpa only [← (vertex P R d).labels.act_mul, mul_assoc, inv_mul_cancel, mul_one] using he

theorem deckCenter_injective {D : Deck G} (hJ : D.J = centerStab A) :
    Function.Injective (deckCenter A D) := by
  intro i j heq
  have hmem : D.rep i * (D.rep j)⁻¹ ∈ D.J := by
    rw [hJ]
    change (vertex P R d).labels.act (A.c A.first) (D.rep i * (D.rep j)⁻¹) = A.c A.first
    rw [(vertex P R d).labels.act_mul]
    change (vertex P R d).labels.act (deckCenter A D i) (D.rep j)⁻¹ = A.c A.first
    rw [heq]
    change (vertex P R d).labels.act ((vertex P R d).labels.act (A.c A.first) (D.rep j)) (D.rep j)⁻¹ =
      A.c A.first
    rw [← (vertex P R d).labels.act_mul, mul_inv_cancel, (vertex P R d).labels.act_one]
  have hcos : atCoset D.J (D.rep i) = atCoset D.J (D.rep j) := (cosets_iff D.J _ _).mpr hmem
  rw [D.rep_eq i, D.rep_eq j] at hcos
  exact D.roster.injective hcos

variable (l : List G) (hl : listGroup l = ⊤)

/-- Compressed generator list of `leafStab A`. -/
def rootLeafGens : List G :=
  compressGenerators (Sift.stabilizerList A.action A.first l)

include hl in
theorem rootLeafGens_eq : listGroup (rootLeafGens A l) = leafStab A := by
  rw [rootLeafGens, compressGenerators, listGroup_compressWith groupMember_spec,
    Sift.stabilizerList_correct, hl, top_inf_eq]

/-- Transporter from `A.first` to `i` if they share the same center, else `1`. -/
def rootStep (i : A.Index) : G :=
  open Classical in
  if A.c i = A.c A.first then Movement.representative A.action A.trans l hl A.first i else 1

theorem rootStep_mem (i : A.Index) : rootStep A l hl i ∈ centerStab A := by
  unfold rootStep
  split_ifs with h
  · change (vertex P R d).labels.act (A.c A.first)
      (Movement.representative A.action A.trans l hl A.first i) = A.c A.first
    rw [← A.rules.equivariance, Movement.moves]
    exact h
  · exact Subgroup.one_mem _

/-- Extra center-fiber transporters over all leaves of `A`. -/
def rootExtra : List G :=
  (List.finRange A.n).map (rootStep A l hl)

/-- Compressed generator list of `centerStab A`. -/
def rootCenterGens : List G :=
  compressGenerators (Sift.stabilizerList A.action A.first l ++ rootExtra A l hl)

theorem rootCenterGens_eq : listGroup (rootCenterGens A l hl) = centerStab A := by
  rw [rootCenterGens, compressGenerators, listGroup_compressWith groupMember_spec,
    listGroup_append, Sift.stabilizerList_correct, hl, top_inf_eq]
  apply le_antisymm
  · apply sup_le (leafStab_le_centerStab A)
    apply (Subgroup.closure_le _).mpr
    rintro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact rootStep_mem A l hl i
  · intro g hg
    let i := A.action.act A.first g
    let t := Movement.representative A.action A.trans l hl A.first i
    have hc : A.c i = A.c A.first := (A.rules.equivariance A.first g).trans hg
    have ht : t ∈ listGroup (rootExtra A l hl) := by
      apply Subgroup.subset_closure
      refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
      unfold rootStep
      rw [ite_eq_left hc]
    have hk : g * t⁻¹ ∈ leafStab A := by
      change A.action.act A.first (g * t⁻¹) = A.first
      rw [A.action.act_mul]
      exact (A.action.act_eq_iff i A.first t⁻¹).mpr (by rw [inv_inv]; exact Movement.moves _ _ _ _ _ _)
    rw [← inv_mul_cancel_right g t]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right ht)

end RootDemand

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
