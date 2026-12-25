module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Deck
public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Tests
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Derived

@[expose] public section

/-!
# Concrete pair-stabilizer deck and orbit demand

Two iterated Schreier stabilizer computations on the original transitive
leaf action produce a generator list for the stabilizer `H` of a
same-center ordered pair `p₀`. Building a `Deck` for `H` with index
bound `A.n ^ 2` supplies an explicit numbered transitive action on the
orbit of `p₀`, shared by both the unequal-kernel orbit demand and the
failed-pair comparison table.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.FiniteAlgebra GI.Position.Batches Ideals Aggregate Module

section PairDeck

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) (l : List G) (p₀ : SameCenter A.c)

/-- Compressed generators of the stabilizer of the first leaf of `p₀`. -/
def stabFirst : List G :=
  compressGenerators (Sift.stabilizerList A.action p₀.1.1 l)

/-- Compressed generators of the stabilizer `H` of the ordered pair `p₀`. -/
def stabList : List G :=
  compressGenerators (Sift.stabilizerList A.action p₀.1.2 (stabFirst A l p₀))

theorem stabFirst_eq (hl : listGroup l = ⊤) :
    listGroup (stabFirst A l p₀) = A.action.stabilizer p₀.1.1 := by
  rw [stabFirst, compressGenerators, listGroup_compressWith groupMember_spec,
    Sift.stabilizerList_correct, hl, top_inf_eq]

theorem stabList_eq (hl : listGroup l = ⊤) :
    listGroup (stabList A l p₀) = pairStab A.rules p₀ := by
  rw [stabList, compressGenerators, listGroup_compressWith groupMember_spec,
    Sift.stabilizerList_correct, stabFirst_eq A l p₀ hl]
  ext g
  change (A.action.act p₀.1.1 g = p₀.1.1 ∧ A.action.act p₀.1.2 g = p₀.1.2) ↔
    (pairAction A.rules).act p₀ g = p₀
  constructor
  · rintro ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext h1 h2)
  · intro h
    exact ⟨congrArg (fun q : SameCenter A.c => q.1.1) h,
      congrArg (fun q : SameCenter A.c => q.1.2) h⟩

theorem pairStab_index_le_sq : (pairStab A.rules p₀).index ≤ A.n ^ 2 := by
  let f : G ⧸ pairStab A.rules p₀ → A.Index × A.Index :=
    Quotient.lift (fun g : G => (A.action.act p₀.1.1 g⁻¹, A.action.act p₀.1.2 g⁻¹)) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ pairStab A.rules p₀ :=
        (QuotientGroup.leftRel_apply (s := pairStab A.rules p₀)).mp hrel
      have h1 : A.action.act p₀.1.1 (g₁⁻¹ * g₂) = p₀.1.1 :=
        pairStab_fix_fst A.rules p₀ ⟨_, hmem⟩
      have h2 : A.action.act p₀.1.2 (g₁⁻¹ * g₂) = p₀.1.2 :=
        pairStab_fix_snd A.rules p₀ ⟨_, hmem⟩
      apply Prod.ext
      · have he := congrArg (fun z => A.action.act z g₂⁻¹) h1
        simpa only [← A.action.act_mul, mul_assoc, mul_inv_cancel, mul_one] using he
      · have he := congrArg (fun z => A.action.act z g₂⁻¹) h2
        simpa only [← A.action.act_mul, mul_assoc, mul_inv_cancel, mul_one] using he)
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep a
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep b
    apply Quotient.sound
    change (QuotientGroup.leftRel (pairStab A.rules p₀)) g₁ g₂
    rw [QuotientGroup.leftRel_apply]
    have h1 : A.action.act p₀.1.1 g₁⁻¹ = A.action.act p₀.1.1 g₂⁻¹ := congrArg Prod.fst hab
    have h2 : A.action.act p₀.1.2 g₁⁻¹ = A.action.act p₀.1.2 g₂⁻¹ := congrArg Prod.snd hab
    apply Subtype.ext
    apply Prod.ext
    · change A.action.act p₀.1.1 (g₁⁻¹ * g₂) = p₀.1.1
      rw [A.action.act_mul, h1, ← A.action.act_mul, inv_mul_cancel, A.action.act_one]
    · change A.action.act p₀.1.2 (g₁⁻¹ * g₂) = p₀.1.2
      rw [A.action.act_mul, h2, ← A.action.act_mul, inv_mul_cancel, A.action.act_one]
  rw [Subgroup.index_eq_card]
  have hle := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_prod, Nat.card_fin, sq] using hle

variable [Finite G] (hl : listGroup l = ⊤)

/-- Explicit numbered cover of the orbit of `p₀` as right cosets of `pairStab A.rules p₀`. -/
def pairDeck : Deck G :=
  Deck.build l hl (pairStab A.rules p₀) (stabList A l p₀) (stabList_eq A l p₀ hl)
    (A.n ^ 2) (pairStab_index_le_sq A p₀)

/-- The same-center ordered pair corresponding to row `i` of `pairDeck`. -/
def pairAt (i : (pairDeck A l p₀ hl).Index) : SameCenter A.c :=
  (pairAction A.rules).act p₀ ((pairDeck A l p₀ hl).rep i)

theorem pairAt_equivariant (i : (pairDeck A l p₀ hl).Index) (g : G) :
    (pairAction A.rules).act (pairAt A l p₀ hl i) g =
      pairAt A l p₀ hl ((pairDeck A l p₀ hl).action.act i g) := by
  let D := pairDeck A l p₀ hl
  have hmem : D.rep i * g * (D.rep (D.action.act i g))⁻¹ ∈ pairStab A.rules p₀ :=
    (D.move_iff i (D.action.act i g) g).mp rfl
  have hfix : (pairAction A.rules).act p₀ (D.rep i * g * (D.rep (D.action.act i g))⁻¹) = p₀ :=
    hmem
  have he := congrArg (fun q => (pairAction A.rules).act q (D.rep (D.action.act i g))) hfix
  simpa only [pairAt, ← (pairAction A.rules).act_mul, mul_assoc, inv_mul_cancel, mul_one] using he

theorem pairDeck_size_pos : 0 < (pairDeck A l p₀ hl).size := by
  rw [(pairDeck A l p₀ hl).index]
  exact Subgroup.index_pos

theorem pairDeck_size_le_sq : (pairDeck A l p₀ hl).size ≤ A.n ^ 2 := by
  rw [(pairDeck A l p₀ hl).index]
  exact pairStab_index_le_sq A p₀

theorem exists_pairAt_eq_p0 : ∃ i : (pairDeck A l p₀ hl).Index, pairAt A l p₀ hl i = p₀ := by
  let D := pairDeck A l p₀ hl
  obtain ⟨i, hi⟩ := D.bijective.2 (QuotientGroup.mk 1)
  refine ⟨i, ?_⟩
  have hmem : D.rep i ∈ pairStab A.rules p₀ := by
    have hcos : atCoset D.J (D.rep i) = QuotientGroup.mk 1 := (D.rep_eq i).trans hi
    have hiff := (cosets_iff D.J (D.rep i) 1).mp (by
      rw [(cosets D.J).act_one]
      exact hcos)
    change D.rep i ∈ D.J
    simpa only [inv_one, mul_one] using hiff
  exact hmem

end PairDeck

section DeckDemand

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Finite G] [Ring W]
    [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d)
    (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))
    (l : List G) (hl : listGroup l = ⊤)

/-- Deterministic simultaneous source witness at row `i` of `pairDeck` and label `g`. -/
def deckU (p₀ : SameCenter A.c) (hall : AllPairsPass A l)
    (i : (pairDeck A l p₀ hl).Index) (g : G) :
    (Corner (pairCenter (pairAt A l p₀ hl i)))ˣ :=
  (pairSourceFind A b (pairAt A l p₀ hl i) g).get
    ((pairSourceFind_isSome A b (pairAt A l p₀ hl i) g).mpr
      (allPairsPass_source A l hall hl g (pairAt A l p₀ hl i)))

/-- Deterministic simultaneous target witness at row `i` of `pairDeck`. -/
def deckV (p₀ : SameCenter A.c) (hall : AllPairsPass A l)
    (i : (pairDeck A l p₀ hl).Index) :
    (Corner (pairCenter (pairAt A l p₀ hl i)))ˣ :=
  (pairTargetFind A b (pairAt A l p₀ hl i) 1).get
    ((pairTargetFind_isSome A b (pairAt A l p₀ hl i) 1).mpr
      (allPairsPass_target A l hall (pairAt A l p₀ hl i)))

theorem deckU_mem (p₀ : SameCenter A.c) (hall : AllPairsPass A l)
    (i : (pairDeck A l p₀ hl).Index) (g : G) :
    deckU A b l hl p₀ hall i g ∈ pairSource A.rules (pairAt A l p₀ hl i) g :=
  pairSourceFind_some A b (Option.some_get _).symm

theorem deckV_mem (p₀ : SameCenter A.c) (hall : AllPairsPass A l)
    (i : (pairDeck A l p₀ hl).Index) :
    deckV A b l hl p₀ hall i ∈ pairTarget A.rules (pairAt A l p₀ hl i) 1 :=
  pairTargetFind_some A b (Option.some_get _).symm

theorem deck_equivariance (p₀ : SameCenter A.c)
    (i : (pairDeck A l p₀ hl).Index) (g : G) :
    pairCenter (pairAt A l p₀ hl ((pairDeck A l p₀ hl).action.act i g)) =
      (vertex P R d).labels.act (pairCenter (pairAt A l p₀ hl i)) g := by
  rw [← pairAt_equivariant A l p₀ hl i g]
  exact A.rules.equivariance (pairAt A l p₀ hl i).1.1 g

theorem deck_normal (p₀ : SameCenter A.c) (hall : AllPairsPass A l)
    (i : (pairDeck A l p₀ hl).Index) (g : G)
    (a : Corner (pairCenter (pairAt A l p₀ hl ((pairDeck A l p₀ hl).action.act i g)))) :
    a ∈ pairK A.rules (pairAt A l p₀ hl ((pairDeck A l p₀ hl).action.act i g)) ↔
      (deckU A b l hl p₀ hall i g).val *
          (vertex P R d).motion.pull (deck_equivariance A l hl p₀ i g).symm a *
          ((deckU A b l hl p₀ hall i g)⁻¹).val ∈
        pairK A.rules (pairAt A l p₀ hl i) := by
  have hcast : ∀ (q : SameCenter A.c) (hq : (pairAction A.rules).act (pairAt A l p₀ hl i) g = q)
      (ep : (vertex P R d).labels.act (pairCenter (pairAt A l p₀ hl i)) g = pairCenter q)
      (a' : Corner (pairCenter q)),
      a' ∈ pairK A.rules q ↔
        (deckU A b l hl p₀ hall i g).val * (vertex P R d).motion.pull ep a' *
          ((deckU A b l hl p₀ hall i g)⁻¹).val ∈ pairK A.rules (pairAt A l p₀ hl i) := by
    rintro q rfl ep a'
    exact normal_of_mem_pairSource A.rules (pairAt A l p₀ hl i) (deckU_mem A b l hl p₀ hall i g) a'
  exact hcast (pairAt A l p₀ hl ((pairDeck A l p₀ hl).action.act i g))
    (pairAt_equivariant A l p₀ hl i g) (deck_equivariance A l hl p₀ i g).symm a

variable [IsSemisimpleRing (vertex P R d).coeff]

def rawDeckDemand (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    Demand P R x y d := by
  let D := pairDeck A l p₀ hl
  have hproper_p0 : centerClosure (pairK A.rules p₀) ≠ ⊤ := by
    have hK2 : centerClosure (castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) = ⊤ := by
      rw [castSubalgebra_centerClosure, castSubalgebra_eq_top_iff]
      exact hspan p₀.1.2
    obtain ⟨eK⟩ := kernelEquiv_of_trans A.rules A.trans p₀.1.1 p₀.1.2
    exact centerClosure_inf_ne_top_of_equiv (hspan p₀.1.1) hK2
      (eK.trans (castSubalgebra_equiv p₀.2.symm (A.rules.K p₀.1.2))) hne
  have hproper_all (i : D.Index) : pairK A.rules (pairAt A l p₀ hl i) ≠ ⊤ := by
    intro htop
    have htop_cc : centerClosure (pairK A.rules (pairAt A l p₀ hl i)) = ⊤ :=
      top_unique (htop.ge.trans (le_centerClosure _))
    obtain ⟨i₀, hi₀⟩ := exists_pairAt_eq_p0 A l p₀ hl
    obtain ⟨g, hg⟩ := D.trans i₀ i
    let eqv := ((vertex P R d).motion.pull (deck_equivariance A l hl p₀ i₀ g).symm).trans
      (conjAlgEquiv (deckU A b l hl p₀ hall i₀ g))
    have hmap : (pairK A.rules (pairAt A l p₀ hl (D.action.act i₀ g))).map eqv.toAlgHom =
        pairK A.rules (pairAt A l p₀ hl i₀) := by
      ext z
      obtain ⟨w, rfl⟩ := eqv.surjective z
      constructor
      · rintro ⟨w', hw', hww⟩
        rw [← eqv.injective hww]
        exact (deck_normal A b l hl p₀ hall i₀ g w').mp hw'
      · intro hz
        exact ⟨w, (deck_normal A b l hl p₀ hall i₀ g w).mpr hz, rfl⟩
    have hcc0 : centerClosure (pairK A.rules (pairAt A l p₀ hl i₀)) = ⊤ := by
      rw [← hmap, centerClosure_map_eq_top_iff, hg]
      exact htop_cc
    have hcast : ∀ (q : SameCenter A.c), q = p₀ →
        centerClosure (pairK A.rules q) = ⊤ → centerClosure (pairK A.rules p₀) = ⊤ := by
      rintro q rfl h; exact h
    exact hproper_p0 (hcast _ hi₀ hcc0)
  let rawLeaves : Leaves (vertex P R d).motion D.action (fun i => pairCenter (pairAt A l p₀ hl i)) :=
    { equivariance := deck_equivariance A l hl p₀
      K := fun i => pairK A.rules (pairAt A l p₀ hl i)
      proper := hproper_all
      U := deckU A b l hl p₀ hall
      V := deckV A b l hl p₀ hall
      identity := fun i =>
        pairSource_ratio A.rules (pairAt A l p₀ hl i)
          (pairSource_one A.rules (pairAt A l p₀ hl i)) (deckU_mem A b l hl p₀ hall i 1)
      product := fun i g h => by
        have h1 := deckU_mem A b l hl p₀ hall i g
        have h2' := deckU_mem A b l hl p₀ hall (D.action.act i g) h
        have h2 : ∀ (q : SameCenter A.c)
            (hq : (pairAction A.rules).act (pairAt A l p₀ hl i) g = q)
            (u : (Corner (pairCenter q))ˣ)
            (p1 : (vertex P R d).labels.act (pairCenter (pairAt A l p₀ hl i)) g = pairCenter q)
            (p2 : (vertex P R d).labels.act (pairCenter q) h =
              pairCenter (pairAt A l p₀ hl (D.action.act (D.action.act i g) h))),
            u ∈ pairSource A.rules q h →
            (vertex P R d).motion.mul p1 p2 (deckU A b l hl p₀ hall i g) u ∈
              pairSource A.rules (pairAt A l p₀ hl i) (g * h) := by
          rintro q rfl u p1 p2 hu
          rw [(vertex P R d).motion.mul_end p1 p2
            (A.rules.step (A.action.act (pairAt A l p₀ hl i).1.1 g) h)]
          exact pairSource_mul A.rules (pairAt A l p₀ hl i) h1 hu
        have hmul := h2 (pairAt A l p₀ hl (D.action.act i g))
          (pairAt_equivariant A l p₀ hl i g) (deckU A b l hl p₀ hall (D.action.act i g) h)
          (deck_equivariance A l hl p₀ i g).symm
          (deck_equivariance A l hl p₀ (D.action.act i g) h).symm h2'
        exact pairSource_ratio A.rules (pairAt A l p₀ hl i) hmul
          (deckU_mem A b l hl p₀ hall i (g * h))
      normal := deck_normal A b l hl p₀ hall }
  exact
    { n := D.size
      pos := pairDeck_size_pos A l p₀ hl
      action := D.action
      trans := D.trans
      c := fun i => pairCenter (pairAt A l p₀ hl i)
      rules := rawLeaves
      source := fun {g p r} h i =>
        pairSource_ratio A.rules (pairAt A l p₀ hl i)
          (correction_mem_pairSource A h (pairAt A l p₀ hl i))
          (deckU_mem A b l hl p₀ hall i g)
      target := fun {g p r} h i => by
        have hmem := correction_mem_pairTarget A h (pairAt A l p₀ hl i)
        have hanchor : targetAnchor rawLeaves i g ∈ pairTarget A.rules (pairAt A l p₀ hl i) g := by
          have h1 := deckU_mem A b l hl p₀ hall i g
          have h2' := deckV_mem A b l hl p₀ hall (D.action.act i g)
          have h2 : ∀ (q : SameCenter A.c)
              (hq : (pairAction A.rules).act (pairAt A l p₀ hl i) g = q)
              (v : (Corner (pairCenter q))ˣ)
              (p1 : (vertex P R d).labels.act (pairCenter (pairAt A l p₀ hl i)) g = pairCenter q),
              v ∈ pairTarget A.rules q 1 →
              (vertex P R d).motion.mul p1 ((vertex P R d).labels.act_one _)
                (deckU A b l hl p₀ hall i g) v ∈
                pairTarget A.rules (pairAt A l p₀ hl i) g := by
            rintro q rfl v p1 hv
            have hm := pairSource_mul_target A.rules (pairAt A l p₀ hl i) h1 hv
            rw [mul_one] at hm
            rwa [(vertex P R d).motion.mul_end p1 ((vertex P R d).labels.act_one _)
              (A.rules.step (A.action.act (pairAt A l p₀ hl i).1.1 g) 1)]
          exact h2 (pairAt A l p₀ hl (D.action.act i g))
            (pairAt_equivariant A l p₀ hl i g) (deckV A b l hl p₀ hall (D.action.act i g))
            (deck_equivariance A l hl p₀ i g).symm h2'
        apply (mem_T_iff_ratio rawLeaves i g (targetAnchor_mem rawLeaves i g) _).mpr
        exact pairTarget_ratio A.rules (pairAt A l p₀ hl i) hmem hanchor }

theorem rawDeckDemand_centerClosure_ne_top
    (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    centerClosure ((rawDeckDemand A b l hl hspan hall p₀ hne).rules.K
      (rawDeckDemand A b l hl hspan hall p₀ hne).first) ≠ ⊤ := by
  let D₀ := rawDeckDemand A b l hl hspan hall p₀ hne
  obtain ⟨i₀, hi₀⟩ := exists_pairAt_eq_p0 A l p₀ hl
  have hproper_p0 : centerClosure (pairK A.rules p₀) ≠ ⊤ := by
    have hK2 : centerClosure (castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) = ⊤ := by
      rw [castSubalgebra_centerClosure, castSubalgebra_eq_top_iff]
      exact hspan p₀.1.2
    obtain ⟨eK⟩ := kernelEquiv_of_trans A.rules A.trans p₀.1.1 p₀.1.2
    exact centerClosure_inf_ne_top_of_equiv (hspan p₀.1.1) hK2
      (eK.trans (castSubalgebra_equiv p₀.2.symm (A.rules.K p₀.1.2))) hne
  have hi₀_ne : centerClosure (D₀.rules.K i₀) ≠ ⊤ := by
    have hcast : ∀ (q : SameCenter A.c), q = p₀ →
        centerClosure (pairK A.rules q) = ⊤ → centerClosure (pairK A.rules p₀) = ⊤ := by
      rintro q rfl h; exact h
    exact fun h => hproper_p0 (hcast _ hi₀ h)
  exact centerClosure_ne_top_all D₀.rules D₀.trans hi₀_ne D₀.first

/-- Concrete center-closed necessary demand on `pairDeck` when all pair tests succeed and
`p₀` has unequal leaf kernels. -/
def deckDemand (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    Demand P R x y d :=
  enlargeDemand (rawDeckDemand A b l hl hspan hall p₀ hne)
    (rawDeckDemand_centerClosure_ne_top A b l hl hspan hall p₀ hne)

theorem deckDemand_linear (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    (deckDemand A b l hl hspan hall p₀ hne).Linear :=
  enlargeDemand_linear _ _

theorem deckDemand_n (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    (deckDemand A b l hl hspan hall p₀ hne).n = (pairDeck A l p₀ hl).size := rfl

theorem deckDemand_n_le_sq (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    (deckDemand A b l hl hspan hall p₀ hne).n ≤ A.n ^ 2 :=
  pairDeck_size_le_sq A l p₀ hl

theorem deckDemand_size (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    (deckDemand A b l hl hspan hall p₀ hne).size = A.size := by
  dsimp [deckDemand, enlargeDemand, rawDeckDemand, Demand.size]
  exact A.common _

theorem deckDemand_action (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    (deckDemand A b l hl hspan hall p₀ hne).action = (pairDeck A l p₀ hl).action := rfl

theorem deckDemand_c (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2))
    (i : (pairDeck A l p₀ hl).Index) :
    (deckDemand A b l hl hspan hall p₀ hne).c i = pairCenter (pairAt A l p₀ hl i) := rfl

theorem deckDemand_K (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2))
    (i : (pairDeck A l p₀ hl).Index) :
    (deckDemand A b l hl hspan hall p₀ hne).rules.K i =
      centerClosure (pairK A.rules (pairAt A l p₀ hl i)) := rfl

theorem deckDemand_U (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2))
    (i : (pairDeck A l p₀ hl).Index) (g : G) :
    (deckDemand A b l hl hspan hall p₀ hne).rules.U i g = deckU A b l hl p₀ hall i g := rfl

theorem deckDemand_V (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (hall : AllPairsPass A l) (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2))
    (i : (pairDeck A l p₀ hl).Index) :
    (deckDemand A b l hl hspan hall p₀ hne).rules.V i = deckV A b l hl p₀ hall i := rfl

end DeckDemand

end GI.Auxiliary.SingleExponential.Components.Subfields
