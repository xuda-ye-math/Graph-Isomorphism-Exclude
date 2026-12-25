module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.State
public import GIReduce.Auxiliary.SingleExponential.Components.Common.Finish
public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Center
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Pairs

@[expose] public section

/-!
# Deterministic level row tests, lifted linear demands, and pullback leaves

For any coset deck `D` with `D.J ≤ centerStab A`, `deckLevel A D hJ` is the
equivariant `Synchronization.Level` assigning each row `j : D.Index` its
subset `D.subset A.action A.first j` of original leaves. Testing all nodes on
the identity target and generator sources via `Common.find` produces a
deterministic `liftDemandDet` preserving `Demand.Linear`, while pulling `A`
back along `D.origin A.action A.first` for `D.J ≤ leafStab A` yields the
singleton-occurrence demand `pullbackDemand`. In both cases, parent-over-child
level success is equivalent to `deckLevel` success directly on `A`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Ideals Aggregate Module MulOpposite

section DeckLevelSec

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d)

/-- The `Synchronization.Level` assigning each row `j : D.Index` its leaf subset
`D.subset A.action A.first j`. -/
def deckLevel (D : Deck G) (hJ : D.J ≤ centerStab A) :
    Level (vertex P R d).motion A.action A.c D.action (deckCenter A D) where
  equiv := deckCenter_equivariant A hJ
  mem j := D.subset A.action A.first j
  nonempty j := Covering.inhabited A.action A.first D.J (D.roster.atRow j)
  fiber j _ hz := deckCenter_subset A hJ j hz
  act_mem j g z hz := (D.subset_move A.action A.first j z g).mpr hz

/-- Joint source space for row `j : D.Index` and group element `g : G`. -/
def levelSourceSpace (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index) (g : G) :
    Submodule (ZMod p) (Corner (deckCenter A D j)) :=
  Synchronization.space A.rules (D.subset A.action A.first j) (fun _ hz => deckCenter_subset A hJ j hz)
    (fun z _ => A.rules.U z g)

/-- Joint identity-target space for row `j : D.Index`. -/
def levelTargetSpace (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index) :
    Submodule (ZMod p) (Corner (deckCenter A D j)) :=
  Synchronization.space A.rules (D.subset A.action A.first j) (fun _ hz => deckCenter_subset A hJ j hz)
    (fun z _ => A.rules.V z)

theorem nodeAlg_eq_iInf_rows (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index) :
    ((deckLevel A D hJ).nodeAlg A.rules j).toSubmodule =
      ⨅ r : Fin (D.rows A.action A.first j).length,
        (localAlg A.rules (D.subset A.action A.first j) (fun _ hz => deckCenter_subset A hJ j hz)
          ((D.rows A.action A.first j).get r)
          ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r))).toSubmodule := by
  ext a
  simp only [Subalgebra.mem_toSubmodule, Submodule.mem_iInf, Level.nodeAlg, mem_joint, mem_localAlg]
  constructor
  · intro h r
    exact h _ ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r))
  · intro h z hz
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp ((D.mem_rows A.action A.first j z).mpr hz)
    have hcongr : ∀ {z₁ z₂ : A.Index} (ez : z₁ = z₂)
        (h₁ : A.c z₁ = deckCenter A D j) (h₂ : A.c z₂ = deckCenter A D j),
        eqAlg (F := ZMod p) h₁.symm a ∈ A.rules.K z₁ →
        eqAlg (F := ZMod p) h₂.symm a ∈ A.rules.K z₂ := by
      rintro _ _ rfl _ _
      exact id
    exact hcongr hr (deckCenter_subset A hJ j ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r)))
      (deckCenter_subset A hJ j hz) (h r)

theorem levelSpace_eq_iInf_rows (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index)
    (v : ∀ z : A.Index, (Corner (A.c z))ˣ) :
    Synchronization.space A.rules (D.subset A.action A.first j)
        (fun _ hz => deckCenter_subset A hJ j hz) (fun z _ => v z) =
      ⨅ r : Fin (D.rows A.action A.first j).length,
        translatedSpace
          (localAlg A.rules (D.subset A.action A.first j) (fun _ hz => deckCenter_subset A hJ j hz)
            ((D.rows A.action A.first j).get r)
            ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r)))
          (eqUnit (F := ZMod p)
            (deckCenter_subset A hJ j ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r)))
            (v ((D.rows A.action A.first j).get r))) := by
  ext a
  simp only [mem_space, Submodule.mem_iInf, translatedSpace, Submodule.mem_comap,
    Subalgebra.mem_toSubmodule, LinearMap.mulRight_apply, mem_localAlg]
  constructor
  · intro h r
    have h1 := h _ ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r))
    have he : eqAlg (F := ZMod p)
        (deckCenter_subset A hJ j ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r))).symm
        ((eqUnit (F := ZMod p)
          (deckCenter_subset A hJ j ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r)))
          (v ((D.rows A.action A.first j).get r)))⁻¹).val =
        ((v ((D.rows A.action A.first j).get r))⁻¹).val := by
      rw [← eqUnit_val, map_inv, eqUnit_symm_apply]
    rwa [map_mul, he]
  · intro h z hz
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp ((D.mem_rows A.action A.first j z).mpr hz)
    have h1 := h r
    have he : eqAlg (F := ZMod p)
        (deckCenter_subset A hJ j ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r))).symm
        ((eqUnit (F := ZMod p)
          (deckCenter_subset A hJ j ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r)))
          (v ((D.rows A.action A.first j).get r)))⁻¹).val =
        ((v ((D.rows A.action A.first j).get r))⁻¹).val := by
      rw [← eqUnit_val, map_inv, eqUnit_symm_apply]
    rw [map_mul, he] at h1
    have hcongr : ∀ {z₁ z₂ : A.Index} (ez : z₁ = z₂)
        (h₁ : A.c z₁ = deckCenter A D j) (h₂ : A.c z₂ = deckCenter A D j),
        eqAlg (F := ZMod p) h₁.symm a * ((v z₁)⁻¹).val ∈ A.rules.K z₁ →
        eqAlg (F := ZMod p) h₂.symm a * ((v z₂)⁻¹).val ∈ A.rules.K z₂ := by
      rintro _ _ rfl _ _
      exact id
    exact hcongr hr (deckCenter_subset A hJ j ((D.mem_rows A.action A.first j _).mp (List.get_mem _ r)))
      (deckCenter_subset A hJ j hz) h1

variable (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))

/-- Deterministic search for a simultaneous source unit at row `j : D.Index` and label `g : G`. -/
def levelSourceFind (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index) (g : G) :
    Option (Corner (deckCenter A D j))ˣ :=
  Common.find (b (deckCenter A D j)).2 ((deckLevel A D hJ).nodeAlg A.rules j).toSubmodule
    (levelSourceSpace A D hJ j g)

/-- Deterministic search for a simultaneous target unit at row `j : D.Index`. -/
def levelTargetFind (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index) :
    Option (Corner (deckCenter A D j))ˣ :=
  Common.find (b (deckCenter A D j)).2 ((deckLevel A D hJ).nodeAlg A.rules j).toSubmodule
    (levelTargetSpace A D hJ j)

private theorem post_eq_mulRight {C : Type} [Ring C] [Algebra (ZMod p) C] (a : C) :
    Common.post p C (op a) = LinearMap.mulRight (ZMod p) a := by
  ext z
  rfl

private theorem space_nonempty_iff_map (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index)
    (v : ∀ z : A.Index, (Corner (A.c z))ˣ) :
    (∃ u : (Corner (deckCenter A D j))ˣ,
        u.val ∈ Synchronization.space A.rules (D.subset A.action A.first j)
          (fun _ hz => deckCenter_subset A hJ j hz) (fun z _ => v z)) ↔
      ∃ u : (Corner (deckCenter A D j))ˣ,
        ((deckLevel A D hJ).nodeAlg A.rules j).toSubmodule.map
            (LinearMap.mulRight (ZMod p) u.val) =
          Synchronization.space A.rules (D.subset A.action A.first j)
            (fun _ hz => deckCenter_subset A hJ j hz) (fun z _ => v z) := by
  refine exists_congr fun u => ⟨fun hu => ?_, fun hmap => ?_⟩
  · ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Synchronization.translate A.rules _ _ hu x).mp hx
    · intro ha
      refine ⟨a * (u⁻¹).val, ?_, by simp [mul_assoc]⟩
      apply (Synchronization.translate A.rules _ _ hu _).mpr
      simpa [mul_assoc] using ha
  · rw [← hmap]
    exact ⟨1, ((deckLevel A D hJ).nodeAlg A.rules j).one_mem, one_mul u.val⟩

theorem levelSourceFind_some {D : Deck G} {hJ : D.J ≤ centerStab A} {j : D.Index} {g : G}
    {u : (Corner (deckCenter A D j))ˣ} (h : levelSourceFind A b D hJ j g = some u) :
    (deckLevel A D hJ).nodeSource A.rules j g u := by
  have hmap := Common.find_some (b (deckCenter A D j)).2 _ _ h
  apply (Synchronization.source_iff A.rules _ _ g u).mpr
  change u.val ∈ levelSourceSpace A D hJ j g
  rw [← hmap]
  exact ⟨1, ((deckLevel A D hJ).nodeAlg A.rules j).one_mem, one_mul u.val⟩

theorem levelSourceFind_isSome (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index) (g : G) :
    (levelSourceFind A b D hJ j g).isSome ↔
      ∃ u, (deckLevel A D hJ).nodeSource A.rules j g u := by
  rw [levelSourceFind, Common.find_iff]
  have h1 : (∃ u : (Corner (deckCenter A D j))ˣ,
      ((deckLevel A D hJ).nodeAlg A.rules j).toSubmodule.map
        (Common.post p (Corner (deckCenter A D j)) (op u.val)) =
        levelSourceSpace A D hJ j g) ↔
      ∃ u : (Corner (deckCenter A D j))ˣ,
        u.val ∈ levelSourceSpace A D hJ j g := by
    rw [levelSourceSpace, space_nonempty_iff_map]
    exact exists_congr fun u => by rw [post_eq_mulRight]
  rw [h1]
  exact exists_congr fun u => (Synchronization.source_iff A.rules _ _ g u).symm

theorem levelTargetFind_some {D : Deck G} {hJ : D.J ≤ centerStab A} {j : D.Index}
    {u : (Corner (deckCenter A D j))ˣ} (h : levelTargetFind A b D hJ j = some u) :
    (deckLevel A D hJ).nodeTarget A.rules j 1 u := by
  have hmap := Common.find_some (b (deckCenter A D j)).2 _ _ h
  apply (Synchronization.target_one_iff A.rules _ _ u).mpr
  change u.val ∈ levelTargetSpace A D hJ j
  rw [← hmap]
  exact ⟨1, ((deckLevel A D hJ).nodeAlg A.rules j).one_mem, one_mul u.val⟩

theorem levelTargetFind_isSome (D : Deck G) (hJ : D.J ≤ centerStab A) (j : D.Index) :
    (levelTargetFind A b D hJ j).isSome ↔
      ∃ u, (deckLevel A D hJ).nodeTarget A.rules j 1 u := by
  rw [levelTargetFind, Common.find_iff]
  have h1 : (∃ u : (Corner (deckCenter A D j))ˣ,
      ((deckLevel A D hJ).nodeAlg A.rules j).toSubmodule.map
        (Common.post p (Corner (deckCenter A D j)) (op u.val)) =
        levelTargetSpace A D hJ j) ↔
      ∃ u : (Corner (deckCenter A D j))ˣ,
        u.val ∈ levelTargetSpace A D hJ j := by
    rw [levelTargetSpace, space_nonempty_iff_map]
    exact exists_congr fun u => by rw [post_eq_mulRight]
  rw [h1]
  exact exists_congr fun u => (Synchronization.target_one_iff A.rules _ _ u).symm

/-- Monotonicity of level success under subgroup refinement `D₁.J ≤ D₂.J`. -/
theorem deckLevel_successful_mono {D₁ D₂ : Deck G} (h0₂ : UnitBase D₂)
    (hsub : D₁.J ≤ D₂.J) (hJ₁ : D₁.J ≤ centerStab A) (hJ₂ : D₂.J ≤ centerStab A)
    {l : List G} (hs : (deckLevel A D₂ hJ₂).Successful A.rules l) :
    (deckLevel A D₁ hJ₁).Successful A.rules l := by
  have hsub_mem (j : D₁.Index) {z : A.Index} (hz : z ∈ D₁.subset A.action A.first j) :
      z ∈ D₂.subset A.action A.first (proj D₁ D₂ j) := by
    rw [← proj_subset_union A.action A.first h0₂ hsub (proj D₁ D₂ j)]
    exact Set.mem_biUnion rfl hz
  refine ⟨fun j g hg => ?_, fun j => ?_⟩
  · obtain ⟨u, hu⟩ := hs.source (proj D₁ D₂ j) g hg
    refine ⟨eqUnit (F := ZMod p) (deckCenter_proj A h0₂ hJ₂ j).symm u, fun z hz => ?_⟩
    rw [eqUnit_comp]
    exact hu z (hsub_mem j hz)
  · obtain ⟨v, hv⟩ := hs.target (proj D₁ D₂ j)
    refine ⟨eqUnit (F := ZMod p) (deckCenter_proj A h0₂ hJ₂ j).symm v, fun z hz => ?_⟩
    rw [eqUnit_comp]
    exact hv z (hsub_mem j hz)

end DeckLevelSec

section DeterministicLift

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d)
    (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))
    (l : List G) (hl : listGroup l = ⊤)
    (D : Deck G) (hJ : D.J ≤ centerStab A)
    (hs : (deckLevel A D hJ).Successful A.rules l)

/-- Deterministic simultaneous source unit for row `j : D.Index` and arbitrary label `g : G`. -/
def liftU (j : D.Index) (g : G) : (Corner (deckCenter A D j))ˣ :=
  (levelSourceFind A b D hJ j g).get
    ((levelSourceFind_isSome A b D hJ j g).mpr (hs.all_source _ _ hl g j))

/-- Deterministic simultaneous target unit for row `j : D.Index`. -/
def liftV (j : D.Index) : (Corner (deckCenter A D j))ˣ :=
  (levelTargetFind A b D hJ j).get
    ((levelTargetFind_isSome A b D hJ j).mpr (hs.target j))

theorem liftU_spec (j : D.Index) (g : G) :
    (deckLevel A D hJ).nodeSource A.rules j g (liftU A b l hl D hJ hs j g) :=
  levelSourceFind_some A b (Option.some_get _).symm

theorem liftV_spec (j : D.Index) :
    (deckLevel A D hJ).nodeTarget A.rules j 1 (liftV A b l D hJ hs j) :=
  levelTargetFind_some A b (Option.some_get _).symm

/-- Deterministic `Leaves` lifted to `D.Index` via `Common.find`. -/
def liftLeaves : Leaves (vertex P R d).motion D.action (deckCenter A D) where
  equivariance := deckCenter_equivariant A hJ
  K := (deckLevel A D hJ).nodeAlg A.rules
  proper := (deckLevel A D hJ).nodeAlg_proper A.rules
  U := liftU A b l hl D hJ hs
  V := liftV A b l D hJ hs
  identity j :=
    Synchronization.source_ratio A.rules _ _ ((deckLevel A D hJ).nodeSource_one A.rules j)
      (liftU_spec A b l hl D hJ hs j 1)
  product j g h :=
    Synchronization.source_ratio A.rules _ _
      ((deckLevel A D hJ).nodeSource_mul A.rules
        (liftU_spec A b l hl D hJ hs j g)
        (liftU_spec A b l hl D hJ hs (D.action.act j g) h))
      (liftU_spec A b l hl D hJ hs j (g * h))
  normal j g a :=
    (deckLevel A D hJ).nodeSource_normal A.rules (liftU_spec A b l hl D hJ hs j g) a

theorem liftLeaves_S (j : D.Index) (g : G) (u : (Corner (deckCenter A D j))ˣ) :
    u ∈ (liftLeaves A b l hl D hJ hs).S j g ↔ (deckLevel A D hJ).nodeSource A.rules j g u := by
  have hU := liftU_spec A b l hl D hJ hs j g
  constructor
  · exact fun hr => Synchronization.source_of_ratio A.rules _ _ hU hr
  · exact fun hu => Synchronization.source_ratio A.rules _ _ hu hU

theorem liftLeaves_T (j : D.Index) (g : G) (u : (Corner (deckCenter A D j))ˣ) :
    u ∈ (liftLeaves A b l hl D hJ hs).T j g ↔ (deckLevel A D hJ).nodeTarget A.rules j g u := by
  have hU := liftU_spec A b l hl D hJ hs j g
  have hV := liftV_spec A b l D hJ hs (D.action.act j g)
  have hUV : (deckLevel A D hJ).nodeTarget A.rules j g
      ((vertex P R d).motion.mul ((deckLevel A D hJ).step j g) ((vertex P R d).labels.act_one _)
        (liftU A b l hl D hJ hs j g) (liftV A b l D hJ hs (D.action.act j g))) := by
    have h1 := (deckLevel A D hJ).nodeSource_target A.rules hU hV
    rw [mul_one, (vertex P R d).motion.mul_end _ _ ((vertex P R d).labels.act_one _)] at h1
    exact h1
  have hmem : (vertex P R d).motion.mul ((deckLevel A D hJ).step j g) ((vertex P R d).labels.act_one _)
      (liftU A b l hl D hJ hs j g) (liftV A b l D hJ hs (D.action.act j g)) ∈
      (liftLeaves A b l hl D hJ hs).T j g :=
    ⟨_, (liftLeaves A b l hl D hJ hs).base j g, rfl⟩
  rw [Synchronization.target_iff_single (liftLeaves A b l hl D hJ hs) j g hmem]
  constructor
  · exact fun hr => Synchronization.target_of_ratio A.rules _ _ hUV hr
  · exact fun hu => Synchronization.target_ratio A.rules _ _ hu hUV

/-- Deterministic lifted `Demand` on `D.Index` using `Common.find` witnesses. -/
def liftDemandDet : Demand P R x y d where
  n := D.size
  pos := List.length_pos_of_mem (D.complete (QuotientGroup.mk 1))
  action := D.action
  trans := D.trans
  c := deckCenter A D
  rules := liftLeaves A b l hl D hJ hs
  source h j := by
    rw [liftLeaves_S]
    intro z hz
    rw [eqUnit_congr (F := ZMod p) (deckCenter_subset A hJ j hz).symm
      (fun k => (vertex P R d).correction k (allowed d h))]
    exact A.source h z
  target h j := by
    rw [liftLeaves_T]
    intro z hz
    rw [eqUnit_congr (F := ZMod p) (deckCenter_subset A hJ j hz).symm
      (fun k => (vertex P R d).correction k (allowed d h))]
    exact A.target h z

theorem liftDemandDet_linear (hlin : A.Linear) :
    (liftDemandDet A b l hl D hJ hs).Linear := by
  change ∀ j : D.Index,
    Subalgebra.center (ZMod p) (Corner (deckCenter A D j)) ≤ (deckLevel A D hJ).nodeAlg A.rules j
  intro j a ha
  refine (mem_joint A.rules (D.subset A.action A.first j) (fun _ hz => deckCenter_subset A hJ j hz) a).mpr ?_
  intro z hz
  apply hlin z
  rw [Subalgebra.mem_center_iff (R := ZMod p)] at ha ⊢
  intro c
  have h1 := ha (eqAlg (F := ZMod p) (deckCenter_subset A hJ j hz) c)
  have h2 := congrArg (eqAlg (F := ZMod p) (deckCenter_subset A hJ j hz).symm) h1
  rw [map_mul, map_mul, eqAlg_symm_apply] at h2
  exact h2

theorem liftDemandDet_size : (liftDemandDet A b l hl D hJ hs).size = A.size := by
  have h1 := deckCenter_subset A hJ (liftDemandDet A b l hl D hJ hs).first
    (Classical.choose_spec ((deckLevel A D hJ).nonempty _))
  change finrank (ZMod p) (Corner (deckCenter A D (liftDemandDet A b l hl D hJ hs).first)) = A.size
  rw [← h1]
  exact A.common _

theorem liftDemandDet_common_successful (hroot : D.J = centerStab A) :
    Common.Successful (liftDemandDet A b l hl D hJ hs).rules l := by
  have hinj : Function.Injective (liftDemandDet A b l hl D hJ hs).c :=
    deckCenter_injective A hroot
  exact ⟨injective_exists_target (liftDemandDet A b l hl D hJ hs).rules hinj,
    fun j => injective_exists_source (liftDemandDet A b l hl D hJ hs).rules hinj (l.get j)⟩

end DeterministicLift

section PullbackSec

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) (D : Deck G)

/-- Original leaf index associated to occurrence `w : D.Index`. -/
def leafOf (w : D.Index) : A.Index :=
  D.origin A.action A.first w

theorem leafOf_equivariant (hK : D.J ≤ leafStab A) (w : D.Index) (g : G) :
    leafOf A D (D.action.act w g) = A.action.act (leafOf A D w) g :=
  D.origin_move A.action A.first hK w g

theorem leafOf_center (w : D.Index) :
    A.c (leafOf A D w) = deckCenter A D w :=
  A.rules.equivariance A.first (D.rep w)

/-- Pullback `Leaves` on a singleton-occurrence deck `D` with `D.J ≤ leafStab A`. -/
def pullbackLeaves (hK : D.J ≤ leafStab A) :
    Leaves (vertex P R d).motion D.action (fun w => A.c (leafOf A D w)) where
  equivariance w g := by
    rw [leafOf_equivariant A D hK w g]
    exact A.rules.equivariance (leafOf A D w) g
  K w := A.rules.K (leafOf A D w)
  proper w := A.rules.proper (leafOf A D w)
  U w g := A.rules.U (leafOf A D w) g
  V w := A.rules.V (leafOf A D w)
  identity w := A.rules.identity (leafOf A D w)
  product w g h := by
    have hcongr : ∀ (z₂ z₃ : A.Index)
        (e₂ : A.action.act (leafOf A D w) g = z₂)
        (e₃ : A.action.act z₂ h = z₃)
        (p1 : (vertex P R d).labels.act (A.c (leafOf A D w)) g = A.c z₂)
        (p2 : (vertex P R d).labels.act (A.c z₂) h = A.c z₃),
        ((vertex P R d).motion.mul p1 p2 (A.rules.U (leafOf A D w) g) (A.rules.U z₂ h) *
          (A.rules.U (leafOf A D w) (g * h))⁻¹).val ∈ A.rules.K (leafOf A D w) := by
      rintro _ _ rfl rfl p1 p2
      exact A.rules.product (leafOf A D w) g h
    exact hcongr (leafOf A D (D.action.act w g)) (leafOf A D (D.action.act (D.action.act w g) h))
      (leafOf_equivariant A D hK w g).symm (leafOf_equivariant A D hK (D.action.act w g) h).symm _ _
  normal w g a := by
    have hcongr : ∀ (z₂ : A.Index) (ez : A.action.act (leafOf A D w) g = z₂)
        (p1 : (vertex P R d).labels.act (A.c (leafOf A D w)) g = A.c z₂)
        (a₁ : Corner (A.c z₂)),
        a₁ ∈ A.rules.K z₂ ↔
          (A.rules.U (leafOf A D w) g).val * (vertex P R d).motion.pull p1 a₁ *
            ((A.rules.U (leafOf A D w) g)⁻¹).val ∈ A.rules.K (leafOf A D w) := by
      rintro _ rfl p1 a₁
      exact A.rules.normal (leafOf A D w) g a₁
    exact hcongr (leafOf A D (D.action.act w g)) (leafOf_equivariant A D hK w g).symm _ a

theorem pullbackLeaves_T (hK : D.J ≤ leafStab A) (w : D.Index) (g : G)
    (u : (Corner (A.c (leafOf A D w)))ˣ) :
    u ∈ (pullbackLeaves A D hK).T w g ↔ u ∈ A.rules.T (leafOf A D w) g := by
  have hcongr : ∀ {z₁ z₂ : A.Index} (ez : z₁ = z₂)
      (p1 : (vertex P R d).labels.act (A.c (leafOf A D w)) g = A.c z₁)
      (p2 : (vertex P R d).labels.act (A.c (leafOf A D w)) g = A.c z₂),
      (∃ a ∈ A.rules.S (leafOf A D w) g,
        (vertex P R d).motion.mul p1 ((vertex P R d).labels.act_one (A.c z₁)) a (A.rules.V z₁) = u) ↔
      (∃ a ∈ A.rules.S (leafOf A D w) g,
        (vertex P R d).motion.mul p2 ((vertex P R d).labels.act_one (A.c z₂)) a (A.rules.V z₂) = u) := by
    rintro _ _ rfl _ _
    rfl
  exact hcongr (leafOf_equivariant A D hK w g) _ _

/-- Pullback of `A` onto the singleton-occurrence deck `D` (with `D.J ≤ leafStab A`). -/
def pullbackDemand (hK : D.J ≤ leafStab A) : Demand P R x y d where
  n := D.size
  pos := List.length_pos_of_mem (D.complete (QuotientGroup.mk 1))
  action := D.action
  trans := D.trans
  c w := A.c (leafOf A D w)
  rules := pullbackLeaves A D hK
  source h w := A.source h (leafOf A D w)
  target h w := (pullbackLeaves_T A D hK w _ _).mpr (A.target h (leafOf A D w))

theorem pullbackDemand_linear (hK : D.J ≤ leafStab A) (hlin : A.Linear) :
    (pullbackDemand A D hK).Linear := fun w => hlin (leafOf A D w)

theorem pullbackDemand_size (hK : D.J ≤ leafStab A) : (pullbackDemand A D hK).size = A.size := by
  dsimp [pullbackDemand, Demand.size]
  exact A.common _

end PullbackSec

section ParentChildLevel

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d)

/-- Equivariant `Synchronization.Level` viewing a child deck `D₁` over a parent deck `D₂`
via `proj D₁ D₂`. -/
def projLevel {D₁ D₂ : Deck G} (h0₁ : UnitBase D₁) (h0₂ : UnitBase D₂)
    (hsub : D₁.J ≤ D₂.J) (hJ₂ : D₂.J ≤ centerStab A)
    (c₁ : D₁.Index → (vertex P R d).Center)
    (hc₁ : ∀ z, c₁ z = deckCenter A D₂ (proj D₁ D₂ z)) :
    Level (vertex P R d).motion D₁.action c₁ D₂.action (deckCenter A D₂) where
  equiv := deckCenter_equivariant A hJ₂
  mem y := {z : D₁.Index | proj D₁ D₂ z = y}
  nonempty y := by
    obtain ⟨z, hz⟩ := proj_surjective h0₁ h0₂ hsub y
    exact ⟨z, hz⟩
  fiber y z hz := (hc₁ z).trans (congrArg (deckCenter A D₂) hz)
  act_mem y g z hz := by
    change proj D₁ D₂ (D₁.action.act z g) = D₂.action.act y g
    rw [proj_equivariant h0₂ hsub, hz]

theorem projLevel_lift_successful_iff
    (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))
    (l : List G) (hl : listGroup l = ⊤)
    {D₁ D₂ : Deck G} (h0₁ : UnitBase D₁) (h0₂ : UnitBase D₂)
    (hsub : D₁.J ≤ D₂.J) (hJ₁ : D₁.J ≤ centerStab A) (hJ₂ : D₂.J ≤ centerStab A)
    (hs₁ : (deckLevel A D₁ hJ₁).Successful A.rules l) :
    (projLevel A h0₁ h0₂ hsub hJ₂ (deckCenter A D₁) (deckCenter_proj A h0₂ hJ₂)).Successful
        (liftDemandDet A b l hl D₁ hJ₁ hs₁).rules l ↔
      (deckLevel A D₂ hJ₂).Successful A.rules l := by
  have hunion := proj_subset_union A.action A.first h0₂ hsub
  constructor
  · intro h
    refine ⟨fun y g hg => ?_, fun y => ?_⟩
    · obtain ⟨u, hu⟩ := h.source y g hg
      refine ⟨u, fun x hx => ?_⟩
      change x ∈ D₂.subset A.action A.first y at hx
      rw [← hunion y] at hx
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
      have hzu := (liftLeaves_S A b l hl D₁ hJ₁ hs₁ z g _).mp (hu z hz) x hxz
      rwa [eqUnit_comp] at hzu
    · obtain ⟨v, hv⟩ := h.target y
      refine ⟨v, fun x hx => ?_⟩
      change x ∈ D₂.subset A.action A.first y at hx
      rw [← hunion y] at hx
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
      have hzv := (liftLeaves_T A b l hl D₁ hJ₁ hs₁ z 1 _).mp (hv z hz) x hxz
      rwa [eqUnit_comp] at hzv
  · intro h
    refine ⟨fun y g hg => ?_, fun y => ?_⟩
    · obtain ⟨u, hu⟩ := h.source y g hg
      refine ⟨u, fun z hz => ?_⟩
      change _ ∈ (liftLeaves A b l hl D₁ hJ₁ hs₁).S z g
      rw [liftLeaves_S]
      intro x hxz
      rw [eqUnit_comp]
      apply hu x
      change x ∈ D₂.subset A.action A.first y
      rw [← hunion y]
      exact Set.mem_biUnion hz hxz
    · obtain ⟨v, hv⟩ := h.target y
      refine ⟨v, fun z hz => ?_⟩
      change _ ∈ (liftLeaves A b l hl D₁ hJ₁ hs₁).T z 1
      rw [liftLeaves_T]
      intro x hxz
      rw [eqUnit_comp]
      apply hv x
      change x ∈ D₂.subset A.action A.first y
      rw [← hunion y]
      exact Set.mem_biUnion hz hxz

theorem projLevel_pullback_successful_iff (l : List G)
    {D₁ D₂ : Deck G} (h0₁ : UnitBase D₁) (h0₂ : UnitBase D₂)
    (hsub : D₁.J ≤ D₂.J) (hK₁ : D₁.J ≤ leafStab A) (hJ₂ : D₂.J ≤ centerStab A) :
    (projLevel A h0₁ h0₂ hsub hJ₂ (fun w => A.c (leafOf A D₁ w))
        (fun w => (leafOf_center A D₁ w).trans (deckCenter_proj A h0₂ hJ₂ w))).Successful
        (pullbackDemand A D₁ hK₁).rules l ↔
      (deckLevel A D₂ hJ₂).Successful A.rules l := by
  have hleaf_mem (y : D₂.Index) (w : D₁.Index) (hw : proj D₁ D₂ w = y) :
      leafOf A D₁ w ∈ D₂.subset A.action A.first y := by
    refine ⟨D₁.rep w, ?_, rfl⟩
    rw [← D₂.rep_eq]
    exact (cosets_iff D₂.J _ _).mpr ((proj_eq_iff h0₂ w y).mp hw)
  have hleaf_surj (y : D₂.Index) (x : A.Index) (hx : x ∈ D₂.subset A.action A.first y) :
      ∃ w : D₁.Index, proj D₁ D₂ w = y ∧ leafOf A D₁ w = x := by
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨w, hw⟩ := D₁.bijective.2 (atCoset D₁.J g)
    have h1 : D₁.rep w * g⁻¹ ∈ D₁.J := (cosets_iff D₁.J (D₁.rep w) g).mp ((D₁.rep_eq w).trans hw)
    have h2 : g * (D₂.rep y)⁻¹ ∈ D₂.J := (cosets_iff D₂.J g (D₂.rep y)).mp (hg.trans (D₂.rep_eq y).symm)
    refine ⟨w, ?_, ?_⟩
    · apply (proj_eq_iff h0₂ w y).mpr
      have hmul := D₂.J.mul_mem (hsub h1) h2
      simpa only [mul_assoc, inv_mul_cancel_left] using hmul
    · change A.action.act A.first (D₁.rep w) = A.action.act A.first g
      have hfix : A.action.act A.first (D₁.rep w * g⁻¹) = A.first := hK₁ h1
      have he := congrArg (fun z => A.action.act z g) hfix
      simpa only [← A.action.act_mul, mul_assoc, inv_mul_cancel, mul_one] using he
  have hS_congr : ∀ {z₁ z₂ : A.Index} (ez : z₁ = z₂) {g : G} {i : (vertex P R d).Center}
      (e₁ : A.c z₁ = i) (e₂ : A.c z₂ = i) (u : (Corner i)ˣ),
      eqUnit (F := ZMod p) e₁.symm u ∈ A.rules.S z₁ g →
      eqUnit (F := ZMod p) e₂.symm u ∈ A.rules.S z₂ g := by
    rintro _ _ rfl _ _ _ _ _
    exact id
  have hT_congr : ∀ {z₁ z₂ : A.Index} (ez : z₁ = z₂) {g : G} {i : (vertex P R d).Center}
      (e₁ : A.c z₁ = i) (e₂ : A.c z₂ = i) (u : (Corner i)ˣ),
      eqUnit (F := ZMod p) e₁.symm u ∈ A.rules.T z₁ g →
      eqUnit (F := ZMod p) e₂.symm u ∈ A.rules.T z₂ g := by
    rintro _ _ rfl _ _ _ _ _
    exact id
  constructor
  · intro h
    refine ⟨fun y g hg => ?_, fun y => ?_⟩
    · obtain ⟨u, hu⟩ := h.source y g hg
      refine ⟨u, fun x hx => ?_⟩
      obtain ⟨w, hw, hwx⟩ := hleaf_surj y x hx
      exact hS_congr hwx (deckCenter_subset A hJ₂ y (hleaf_mem y w hw))
        (deckCenter_subset A hJ₂ y hx) u (hu w hw)
    · obtain ⟨v, hv⟩ := h.target y
      refine ⟨v, fun x hx => ?_⟩
      obtain ⟨w, hw, hwx⟩ := hleaf_surj y x hx
      exact hT_congr hwx (deckCenter_subset A hJ₂ y (hleaf_mem y w hw))
        (deckCenter_subset A hJ₂ y hx) v ((pullbackLeaves_T A D₁ hK₁ w 1 _).mp (hv w hw))
  · intro h
    refine ⟨fun y g hg => ?_, fun y => ?_⟩
    · obtain ⟨u, hu⟩ := h.source y g hg
      exact ⟨u, fun w hw => hu (leafOf A D₁ w) (hleaf_mem y w hw)⟩
    · obtain ⟨v, hv⟩ := h.target y
      exact ⟨v, fun w hw => (pullbackLeaves_T A D₁ hK₁ w 1 _).mpr (hv (leafOf A D₁ w) (hleaf_mem y w hw))⟩

end ParentChildLevel

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
