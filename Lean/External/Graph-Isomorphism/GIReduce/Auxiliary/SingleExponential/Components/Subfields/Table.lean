module

public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Orbit
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Restrict
public import GIReduce.Auxiliary.SingleExponential.Operators.Assembly
public import GIReduce.Table.Entries

@[expose] public section

/-!
# Pair comparison table via the second derived subgroup of a pair stabilizer

When a same-center ordered pair `p₀` fails a target or generator source
test while every single-leaf kernel spans its corner over the center,
we form the second derived subgroup `H''` of the pair stabilizer `H` via
two iterated normal-closure commutator steps, enumerate a transversal of
`H''` in `H` of size at most `2 ^ (4 * s)`, and build each table cell on
`pairDeck` by testing the shifted representatives and merging the
surviving cosets. The resulting compatible `Tables.Input G` contains all
physical solutions, has short cell generator lists, and is non-full.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch
open GI.Position.Batches GI.Position.BudgetTest GI.Tables Ideals Aggregate Module
open scoped commutatorElement

section PairTableBuild

variable {p s : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) (l : List G) (hl : listGroup l = ⊤) (p₀ : SameCenter A.c)

/-- Generators of the pair stabilizer `H = pairStab A.rules p₀` as elements of `H`. -/
def stabGens : List (pairStab A.rules p₀) :=
  Covering.inside (pairStab A.rules p₀) (stabList A l p₀) (stabList_eq A l p₀ hl)

theorem stabGens_top : listGroup (stabGens A l hl p₀) = ⊤ :=
  Covering.inside_top _ _ _

theorem stabGens_map :
    (stabGens A l hl p₀).map (pairStab A.rules p₀).subtype = stabList A l p₀ :=
  Covering.inside_map _ _ _

variable [DecidableEq G] [Finite G] (u : G →* Equiv.Perm (Fin s))

/-- Faithful right action of the pair stabilizer `H` on `Fin s` induced by `u`. -/
def stabAction : RightAction (pairStab A.rules p₀) (Fin s) where
  act x g := (u g.val)⁻¹ x
  act_one x := by simp
  act_mul x g h := by simp [mul_inv_rev]

omit [DecidableEq G] [Finite G] in
theorem stabAction_faithful (faithful : Function.Injective u) :
    Function.Injective (stabAction A p₀ u).toPerm := by
  intro g h e
  have h1 : ∀ a : Fin s, u g.val a = u h.val a := fun a => by
    have ha := congrArg (fun q : Equiv.Perm (Fin s) => q a) e
    simpa [stabAction, RightAction.toPerm, ← Equiv.Perm.inv_def] using ha
  exact Subtype.ext (faithful (Equiv.ext h1))

/-- Compressed generator list of `H' = commutator H` inside `H`. -/
def firstGens : List (pairStab A.rules p₀) :=
  NormalList.bracket (stabAction A p₀ u) (List.finRange s)
    (stabGens A l hl p₀) (stabGens A l hl p₀) (stabGens A l hl p₀)

omit [Finite G] in
theorem firstGens_eq (faithful : Function.Injective u) :
    listGroup (firstGens A l hl p₀ u) = firstDerived A.rules p₀ := by
  have hnorm : (listGroup (stabGens A l hl p₀)).Normal := by
    rw [stabGens_top]
    infer_instance
  rw [firstGens, NormalList.bracket_correct (stabAction A p₀ u) (List.finRange s)
    (stabGens A l hl p₀) (stabAction_faithful A p₀ u faithful) List.mem_finRange
    (stabGens_top A l hl p₀), stabGens_top]
  rfl

/-- Compressed generator list of `H'' = secondDerived A.rules p₀` inside `H`. -/
def secondGensH : List (pairStab A.rules p₀) :=
  NormalList.bracket (stabAction A p₀ u) (List.finRange s)
    (stabGens A l hl p₀) (firstGens A l hl p₀ u) (firstGens A l hl p₀ u)

omit [Finite G] in
theorem secondGensH_eq (faithful : Function.Injective u) :
    listGroup (secondGensH A l hl p₀ u) = secondDerived A.rules p₀ := by
  have hnorm : (listGroup (firstGens A l hl p₀ u)).Normal := by
    rw [firstGens_eq A l hl p₀ u faithful]
    infer_instance
  rw [secondGensH, NormalList.bracket_correct (stabAction A p₀ u) (List.finRange s)
    (stabGens A l hl p₀) (stabAction_faithful A p₀ u faithful) List.mem_finRange
    (stabGens_top A l hl p₀), firstGens_eq A l hl p₀ u faithful, secondDerived,
    Subgroup.map_subtype_commutator]

/-- Generator list of `H''` embedded into the ambient group `G`. -/
def secondGens : List G :=
  (secondGensH A l hl p₀ u).map (pairStab A.rules p₀).subtype

omit [Finite G] in
theorem secondGens_eq (faithful : Function.Injective u) :
    listGroup (secondGens A l hl p₀ u) =
      (secondDerived A.rules p₀).map (pairStab A.rules p₀).subtype := by
  rw [secondGens, listGroup_map, secondGensH_eq A l hl p₀ u faithful]

omit [DecidableEq G] [Finite G] in
theorem secondDerived_index_fin (u : G →* Equiv.Perm (Fin s)) (faithful : Function.Injective u) :
    (secondDerived A.rules p₀).index ≤ 2 ^ (4 * s) := by
  have h := secondDerived_index A.rules p₀ u faithful
  simpa only [Fintype.card_fin] using h

/-- Bounded transversal of `H''` in `H` of size at most `2 ^ (4 * s)`. -/
def secondReps (s : ℕ) : List (pairStab A.rules p₀) :=
  open Classical in
  Sift.stages (cosets (secondDerived A.rules p₀)) (QuotientGroup.mk 1)
    (stabGens A l hl p₀) (2 ^ (4 * s))

omit [DecidableEq G] in
theorem secondReps_covers (u : G →* Equiv.Perm (Fin s)) (faithful : Function.Injective u) :
    Covers (secondDerived A.rules p₀) (secondReps A l hl p₀ s) := by
  classical
  intro g
  let L := secondDerived A.rules p₀
  have hmem : atCoset L g ∈ (secondReps A l hl p₀ s).map (atCoset L) := by
    rw [List.mem_map]
    by_contra hmiss
    have hbd := (bounded_iff L (stabGens A l hl p₀) (stabGens_top A l hl p₀) (2 ^ (4 * s))).mpr
      (secondDerived_index_fin A p₀ u faithful)
    rw [← Sift.reached_card] at hbd
    exact hbd.not_gt (Sift.strict_growth _ _ _ (g := g)
      ((stabGens_top A l hl p₀).symm ▸ Subgroup.mem_top g) (2 ^ (4 * s))
      (mt (Sift.mem_reached _ _ _).mp hmiss))
  obtain ⟨r, hr, hcos⟩ := List.mem_map.mp hmem
  refine ⟨r, hr, ?_⟩
  have hrg : r * g⁻¹ ∈ L := (cosets_iff L r g).mp hcos
  have hgr : (r * g⁻¹)⁻¹ ∈ L := L.inv_mem hrg
  simpa only [mul_inv_rev, inv_inv] using hgr

/-- Conjugated `H''` generator list at row `i` of `pairDeck`. -/
def atRowH2 (i : (pairDeck A l p₀ hl).Index) : List G :=
  (secondGens A l hl p₀ u).map (MulAut.conj ((pairDeck A l p₀ hl).rep i)⁻¹).toMonoidHom

/-- Candidate transporter in cell `(i, j)` for transversal index `k`. -/
def cellCand (i j : (pairDeck A l p₀ hl).Index)
    (k : Fin (secondReps A l hl p₀ s).length) : G :=
  ((pairDeck A l p₀ hl).rep i)⁻¹ * ((secondReps A l hl p₀ s).get k).val *
    (pairDeck A l p₀ hl).rep j

/-- Coset branch answer at `(i, j, k)`. -/
def cellBranch (i j : (pairDeck A l p₀ hl).Index)
    (k : Fin (secondReps A l hl p₀ s).length) : Option (GeneratorCoset G) :=
  Centers.constant (atRowH2 A l hl p₀ u i)
    (pairTable A.rules (pairAt A l p₀ hl i) (pairAt A l p₀ hl j))
    (cellCand A l hl p₀ i j k)

/-- Merged and shortened answer for cell `(i, j)` of the pair comparison table. -/
def pairCell (i j : (pairDeck A l p₀ hl).Index) : Tables.Answer G :=
  shorten groupMember (GeneratorCoset.merge (List.ofFn (cellBranch A l hl p₀ u i j)))

omit [DecidableEq G] in
theorem pairAt_injective : Function.Injective (pairAt A l p₀ hl) := by
  intro i₁ i₂ heq
  let D := pairDeck A l p₀ hl
  have hmem : D.rep i₁ * (D.rep i₂)⁻¹ ∈ pairStab A.rules p₀ := by
    change (pairAction A.rules).act p₀ (D.rep i₁ * (D.rep i₂)⁻¹) = p₀
    rw [(pairAction A.rules).act_mul]
    change (pairAction A.rules).act (pairAt A l p₀ hl i₁) (D.rep i₂)⁻¹ = p₀
    rw [heq]
    change (pairAction A.rules).act ((pairAction A.rules).act p₀ (D.rep i₂)) (D.rep i₂)⁻¹ = p₀
    rw [← (pairAction A.rules).act_mul, mul_inv_cancel, (pairAction A.rules).act_one]
  have hcos : atCoset D.J (D.rep i₁) = atCoset D.J (D.rep i₂) :=
    (cosets_iff D.J (D.rep i₁) (D.rep i₂)).mpr hmem
  rw [D.rep_eq i₁, D.rep_eq i₂] at hcos
  exact D.roster.injective hcos

private def conjStabEquiv (i : (pairDeck A l p₀ hl).Index) :
    pairStab A.rules p₀ ≃* pairStab A.rules (pairAt A l p₀ hl i) where
  toFun h :=
    ⟨((pairDeck A l p₀ hl).rep i)⁻¹ * h.val * (pairDeck A l p₀ hl).rep i, by
      change (pairAction A.rules).act (pairAt A l p₀ hl i)
        (((pairDeck A l p₀ hl).rep i)⁻¹ * h.val * (pairDeck A l p₀ hl).rep i) = pairAt A l p₀ hl i
      simp only [pairAt, ← (pairAction A.rules).act_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [(pairAction A.rules).act_mul, show (pairAction A.rules).act p₀ h.val = p₀ from h.property]⟩
  invFun h :=
    ⟨(pairDeck A l p₀ hl).rep i * h.val * ((pairDeck A l p₀ hl).rep i)⁻¹, by
      change (pairAction A.rules).act p₀
        ((pairDeck A l p₀ hl).rep i * h.val * ((pairDeck A l p₀ hl).rep i)⁻¹) = p₀
      rw [(pairAction A.rules).act_mul, (pairAction A.rules).act_mul]
      change (pairAction A.rules).act ((pairAction A.rules).act (pairAt A l p₀ hl i) h.val)
        ((pairDeck A l p₀ hl).rep i)⁻¹ = p₀
      rw [show (pairAction A.rules).act (pairAt A l p₀ hl i) h.val = pairAt A l p₀ hl i from h.property,
        pairAt, ← (pairAction A.rules).act_mul, mul_inv_cancel, (pairAction A.rules).act_one]⟩
  left_inv h := Subtype.ext (by simp [mul_assoc])
  right_inv h := Subtype.ext (by simp [mul_assoc])
  map_mul' h₁ h₂ := Subtype.ext (by simp [mul_assoc])

omit [DecidableEq G] in
private theorem conjStabEquiv_secondDerived (i : (pairDeck A l p₀ hl).Index) :
    (secondDerived A.rules p₀).map (conjStabEquiv A l hl p₀ i).toMonoidHom =
      secondDerived A.rules (pairAt A l p₀ hl i) := by
  let φ := conjStabEquiv A l hl p₀ i
  have h1 : (firstDerived A.rules p₀).map φ.toMonoidHom =
      firstDerived A.rules (pairAt A l p₀ hl i) := by
    change Subgroup.map φ.toMonoidHom ⁅⊤, ⊤⁆ = ⁅⊤, ⊤⁆
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ φ.surjective]
  rw [secondDerived, secondDerived, Subgroup.map_subtype_commutator,
    Subgroup.map_subtype_commutator, Subgroup.map_commutator, h1]

theorem atRowH2_eq (faithful : Function.Injective u) (i : (pairDeck A l p₀ hl).Index) :
    listGroup (atRowH2 A l hl p₀ u i) =
      (secondDerived A.rules (pairAt A l p₀ hl i)).map
        (pairStab A.rules (pairAt A l p₀ hl i)).subtype := by
  rw [atRowH2, listGroup_map, secondGens_eq A l hl p₀ u faithful,
    ← conjStabEquiv_secondDerived A l hl p₀ i]
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    Subgroup.coe_subtype, conjStabEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h.val, ⟨h, hh, rfl⟩, rfl⟩

variable [IsSemisimpleRing (vertex P R d).coeff]

theorem pairCell_exact (faithful : Function.Injective u)
    (hspan : ∀ z, centerClosure (A.rules.K z) = ⊤)
    (i j : (pairDeck A l p₀ hl).Index) :
    answers (pairCell A l hl p₀ u i j) =
      pairTable A.rules (pairAt A l p₀ hl i) (pairAt A l p₀ hl j) := by
  let D := pairDeck A l p₀ hl
  let S := pairTable A.rules (pairAt A l p₀ hl i) (pairAt A l p₀ hl j)
  let Li := listGroup (atRowH2 A l hl p₀ u i)
  have hinv : ∀ b ∈ Li, ∀ g : G, b * g ∈ S ↔ g ∈ S := by
    intro b hb g
    rw [show Li = (secondDerived A.rules (pairAt A l p₀ hl i)).map
      (pairStab A.rules (pairAt A l p₀ hl i)).subtype from atRowH2_eq A l hl p₀ u faithful i] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    exact pairTable_secondDerived_invariant A.rules (pairAt A l p₀ hl i)
      (hspan _) (hspan _) (pairAt A l p₀ hl j) hb' g
  have hbranch (k : Fin (secondReps A l hl p₀ s).length) :
      answers (cellBranch A l hl p₀ u i j k) =
        S ∩ RightSet Li (cellCand A l hl p₀ i j k) :=
    Centers.constant_exact (atRowH2 A l hl p₀ u i) rfl S (cellCand A l hl p₀ i j k)
      (fun b hb => hinv b hb _)
  have hunion : (⋃ z ∈ List.ofFn (cellBranch A l hl p₀ u i j),
      (GeneratorCoset.interpret z).solutions) = S := by
    ext g
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨z, hz, hg⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
      exact (hbranch k ▸ (show g ∈ answers (cellBranch A l hl p₀ u i j k) from hg)).1
    · intro hg
      have hact : D.action.act i g = j :=
        pairAt_injective A l hl p₀ ((pairAt_equivariant A l p₀ hl i g).symm.trans hg.1)
      have hh : D.rep i * g * (D.rep j)⁻¹ ∈ pairStab A.rules p₀ :=
        (D.move_iff i j g).mp hact
      obtain ⟨r, hr, hdiff⟩ := secondReps_covers A l hl p₀ u faithful ⟨_, hh⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨cellBranch A l hl p₀ u i j k, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      change g ∈ answers (cellBranch A l hl p₀ u i j k)
      rw [hbranch k]
      refine ⟨hg, ?_⟩
      rw [mem_rightSet]
      have hmemL : ((D.rep i)⁻¹ * (⟨_, hh⟩ * ((secondReps A l hl p₀ s).get k)⁻¹).val * D.rep i) ∈ Li := by
        rw [show Li = (secondDerived A.rules (pairAt A l p₀ hl i)).map
          (pairStab A.rules (pairAt A l p₀ hl i)).subtype from atRowH2_eq A l hl p₀ u faithful i]
        refine ⟨conjStabEquiv A l hl p₀ i (⟨_, hh⟩ * ((secondReps A l hl p₀ s).get k)⁻¹), ?_, rfl⟩
        rw [← conjStabEquiv_secondDerived A l hl p₀ i]
        exact ⟨_, hdiff, rfl⟩
      have heq : g * (cellCand A l hl p₀ i j k)⁻¹ =
          (D.rep i)⁻¹ * (⟨_, hh⟩ * ((secondReps A l hl p₀ s).get k)⁻¹).val * D.rep i := by
        dsimp [cellCand, D]
        simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      rwa [heq]
  have htern : TernaryClosed S :=
    fun _ _ _ a b c => (pairTable_compatible A.rules).ternary a b c
  rw [pairCell, shorten_exact groupMember groupMember_spec]
  exact (GeneratorCoset.merge_correct _ (hunion.symm ▸ htern)).trans hunion

omit [IsSemisimpleRing (vertex P R d).coeff] in
theorem pairCell_short (faithful : Function.Injective u)
    (i j : (pairDeck A l p₀ hl).Index) (b : GeneratorCoset G)
    (hb : pairCell A l hl p₀ u i j = some b) : b.generators.length ≤ (s + 1) ^ 2 := by
  unfold pairCell shorten at hb
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hlen := compressWith_length u faithful groupMember_spec c.generators
  rw [Nat.card_fin, ← pow_two] at hlen
  exact hlen.trans (Nat.pow_le_pow_left (Nat.le_succ s) 2)

/-- Complete `Tables.Input G` for the orbit pair comparison table on `pairDeck`. -/
def pairTableInput (faithful : Function.Injective u)
    (hspan : ∀ z, centerClosure (A.rules.K z) = ⊤) : Tables.Input G where
  rows := (pairDeck A l p₀ hl).size
  action := (pairDeck A l p₀ hl).action
  cell := pairCell A l hl p₀ u
  compatible := by
    have hent : Tables.entries (pairCell A l hl p₀ u) =
        fun i j => pairTable A.rules (pairAt A l p₀ hl i) (pairAt A l p₀ hl j) :=
      funext fun i => funext fun j => pairCell_exact A l hl p₀ u faithful hspan i j
    rw [hent]
    refine ⟨fun i j g hg => pairAt_injective A l hl p₀
      ((pairAt_equivariant A l p₀ hl i g).symm.trans hg.1),
      fun _ _ _ _ _ _ _ a b c => (pairTable_compatible A.rules).ternary a b c⟩

theorem pairTableInput_solutions (faithful : Function.Injective u)
    (hspan : ∀ z, centerClosure (A.rules.K z) = ⊤) :
    (pairTableInput A l hl p₀ u faithful hspan).solutions =
      Matches (pairDeck A l p₀ hl).action
        (fun i j => pairTable A.rules (pairAt A l p₀ hl i) (pairAt A l p₀ hl j)) := by
  change Matches (pairDeck A l p₀ hl).action (Tables.entries (pairCell A l hl p₀ u)) = _
  have hent : Tables.entries (pairCell A l hl p₀ u) =
      fun i j => pairTable A.rules (pairAt A l p₀ hl i) (pairAt A l p₀ hl j) :=
    funext fun i => funext fun j => pairCell_exact A l hl p₀ u faithful hspan i j
  rw [hent]

theorem solutions_subset_pairTableInput (faithful : Function.Injective u)
    (hspan : ∀ z, centerClosure (A.rules.K z) = ⊤) :
    solutions P R x y ⊆ (pairTableInput A l hl p₀ u faithful hspan).solutions := by
  rw [pairTableInput_solutions]
  rintro g ⟨p, r, h⟩ i
  exact ⟨pairAt_equivariant A l p₀ hl i g, _, correction_mem_pairTarget A h (pairAt A l p₀ hl i)⟩

theorem pairTableInput_ne_univ_of_fails (faithful : Function.Injective u)
    (hspan : ∀ z, centerClosure (A.rules.K z) = ⊤)
    (hfail : ¬ (pairTarget A.rules p₀ 1).Nonempty ∨
      ∃ g ∈ l, ¬ (pairSource A.rules p₀ g).Nonempty) :
    (pairTableInput A l hl p₀ u faithful hspan).solutions ≠ Set.univ := by
  rw [pairTableInput_solutions]
  intro hfull
  obtain ⟨i₀, hi₀⟩ := exists_pairAt_eq_p0 A l p₀ hl
  have hall : ∀ (g : G) (i : (pairDeck A l p₀ hl).Index),
      (pairTarget A.rules (pairAt A l p₀ hl i) g).Nonempty := fun g i =>
    ((hfull.symm ▸ Set.mem_univ g :
      g ∈ Matches (pairDeck A l p₀ hl).action
        (fun i j => pairTable A.rules (pairAt A l p₀ hl i) (pairAt A l p₀ hl j))) i).2
  rcases hfail with ht | ⟨g, _, hs⟩
  · have h1 := hall 1 i₀
    have hcast : ∀ q : SameCenter A.c, q = p₀ →
        (pairTarget A.rules q 1).Nonempty → (pairTarget A.rules p₀ 1).Nonempty := by
      rintro q rfl h; exact h
    exact ht (hcast _ hi₀ h1)
  · have hg := hall g i₀
    have h1 := hall 1 ((pairDeck A l p₀ hl).action.act i₀ g)
    have hdiv := pairTarget_div_target A.rules hg h1
      (((pairAction A.rules).act_one _).trans (pairAt_equivariant A l p₀ hl i₀ g).symm)
    rw [inv_one, mul_one] at hdiv
    have hcast : ∀ q : SameCenter A.c, q = p₀ →
        (pairSource A.rules q g).Nonempty → (pairSource A.rules p₀ g).Nonempty := by
      rintro q rfl h; exact h
    exact hs (hcast _ hi₀ hdiv)

end PairTableBuild

end GI.Auxiliary.SingleExponential.Components.Subfields
