module

public import GIReduce.Auxiliary.SingleExponential.Operators.Paths.Network
public import GIReduce.Auxiliary.SingleExponential.Components.Common.Test
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Deck
public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Equalizer

@[expose] public section

/-!
# Pair-orbit deck, deterministic unit tests, and equalizer demand

For an oriented non-uniform endpoint pair `(v₀, w₀)` at the first failing BFS
layer, two iterated Schreier stabilizer compressions build an explicit
numbered cover `pairDeck` of the pair orbit of size `t = |pairOrbit(v₀, w₀)|`.
At each row `(v, w)` of `pairDeck`, the set of left corner elements satisfying
all arrival equations simultaneously is a linear subspace `pairSolSpace` of
`Corner v.2`, and `Common.find` against `equalizer` decides membership in
`pairSolutions` and returns a deterministic left witness unit. When all
identity-target and generator-source tests pass across `pairDeck`, these
deterministic witnesses assemble a genuine `Demand P R x y d` satisfying the
quadratic bound `t * d_corner ^ 2 ≤ finrank V ^ 2`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Ideals Aggregate Module MulOpposite
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Common
open GI.FiniteAlgebra GI.Position.Batches GI.Tables GI.Sift

section GenericPairFind

variable {p : ℕ} [Fact p.Prime] {G I : Type} [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra (ZMod p) (C i)]
    (N : Network (ZMod p) G I C) (D : N.Guide) (n : ℕ)

/-- Linear subspace of `C v` consisting of elements whose images under all arrivals
from `v` to `u` at layer `n` agree after right multiplication by the `(t, g)`-costs. -/
def pairSolSpace (v u : I) (t : Bool) (g : G) : Submodule (ZMod p) (C v) where
  carrier := {a | ∀ l₁ l₂ : N.Arrival n v u,
    (D.arc l₁).map a * ((D.arc l₁).cost t g).val =
      (D.arc l₂).map a * ((D.arc l₂).cost t g).val}
  zero_mem' l₁ l₂ := by simp only [map_zero, zero_mul]
  add_mem' {a b} ha hb l₁ l₂ := by
    simp only [map_add, add_mul, ha l₁ l₂, hb l₁ l₂]
  smul_mem' r {a} ha l₁ l₂ := by
    simp only [map_smul, smul_mul_assoc, ha l₁ l₂]

theorem mem_pairSolSpace_unit_iff {v u : I} (hne : Nonempty (N.Arrival n v u))
    (t : Bool) (g : G) (a : (C v)ˣ) :
    a.val ∈ pairSolSpace N D n v u t g ↔ D.PairLeft n v u t g a := by
  constructor
  · intro ha
    obtain ⟨l₀⟩ := hne
    refine ⟨(D.arc l₀).out t g a, fun l => ?_⟩
    apply Units.ext
    exact ha l l₀
  · rintro ⟨b, hb⟩ l₁ l₂
    have h1 := congrArg Units.val (hb l₁)
    have h2 := congrArg Units.val (hb l₂)
    exact h1.trans h2.symm

theorem equalizer_post_eq_pairSolSpace_iff {v u : I} (hne : Nonempty (N.Arrival n v u))
    (t : Bool) (g : G) (a : (C v)ˣ) :
    (D.equalizer n v u).toSubmodule.map (Common.post p (C v) (op a.val)) =
      pairSolSpace N D n v u t g ↔ D.PairLeft n v u t g a := by
  constructor
  · intro heq
    rw [← mem_pairSolSpace_unit_iff N D n hne t g a, ← heq]
    refine ⟨1, (D.equalizer n v u).one_mem, ?_⟩
    change (1 : C v) * a.val = a.val
    rw [one_mul]
  · intro ha
    have ha' : a.val ∈ pairSolSpace N D n v u t g :=
      (mem_pairSolSpace_unit_iff N D n hne t g a).mpr ha
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ l₁ l₂
      change (D.arc l₁).map (x * a.val) * ((D.arc l₁).cost t g).val =
        (D.arc l₂).map (x * a.val) * ((D.arc l₂).cost t g).val
      rw [map_mul, map_mul, mul_assoc, mul_assoc, hx l₁ l₂, ha' l₁ l₂]
    · intro hy
      refine ⟨y * (a⁻¹).val, ?_, ?_⟩
      · intro l₁ l₂
        have hmul : (D.arc l₁).map (y * (a⁻¹).val) *
            ((D.arc l₁).map a.val * ((D.arc l₁).cost t g).val) =
          (D.arc l₂).map (y * (a⁻¹).val) *
            ((D.arc l₁).map a.val * ((D.arc l₁).cost t g).val) := by
          calc
            (D.arc l₁).map (y * (a⁻¹).val) *
                ((D.arc l₁).map a.val * ((D.arc l₁).cost t g).val)
                = (D.arc l₁).map (y * (a⁻¹).val * a.val) * ((D.arc l₁).cost t g).val := by
                  rw [← mul_assoc, ← map_mul]
            _ = (D.arc l₁).map y * ((D.arc l₁).cost t g).val := by
                  rw [mul_assoc, Units.inv_mul, mul_one]
            _ = (D.arc l₂).map y * ((D.arc l₂).cost t g).val := hy l₁ l₂
            _ = (D.arc l₂).map (y * (a⁻¹).val * a.val) * ((D.arc l₂).cost t g).val := by
                  rw [mul_assoc, Units.inv_mul, mul_one]
            _ = (D.arc l₂).map (y * (a⁻¹).val) *
                ((D.arc l₂).map a.val * ((D.arc l₂).cost t g).val) := by
                  rw [map_mul, mul_assoc]
            _ = (D.arc l₂).map (y * (a⁻¹).val) *
                ((D.arc l₁).map a.val * ((D.arc l₁).cost t g).val) := by
                  rw [ha' l₁ l₂]
        let b1 : (C u)ˣ := (D.arc l₁).out t g a
        have hm := congrArg (· * (b1⁻¹).val) hmul
        change _ * b1.val * (b1⁻¹).val = _ * b1.val * (b1⁻¹).val at hm
        simpa only [mul_assoc, Units.mul_inv, mul_one] using hm
      · change y * (a⁻¹).val * a.val = y
        rw [mul_assoc, Units.inv_mul, mul_one]

/-- Deterministic unit search for `PairLeft N D n v u t g` via `Common.find`. -/
def pairFind (v u : I) {m : ℕ} (b : Basis (Fin m) (ZMod p) (C v)) (t : Bool) (g : G) :
    Option (C v)ˣ :=
  Common.find b (D.equalizer n v u).toSubmodule (pairSolSpace N D n v u t g)

theorem pairFind_some {v u : I} (hne : Nonempty (N.Arrival n v u))
    {m : ℕ} (b : Basis (Fin m) (ZMod p) (C v)) (t : Bool) (g : G) {a : (C v)ˣ}
    (h : pairFind N D n v u b t g = some a) : D.PairLeft n v u t g a :=
  (equalizer_post_eq_pairSolSpace_iff N D n hne t g a).mp (Common.find_some b _ _ h)

theorem pairFind_isSome {v u : I} (hne : Nonempty (N.Arrival n v u))
    {m : ℕ} (b : Basis (Fin m) (ZMod p) (C v)) (t : Bool) (g : G) :
    (pairFind N D n v u b t g).isSome ↔ g ∈ D.pairSolutions n v u t := by
  rw [pairFind, Common.find_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b', hb'⟩ := (equalizer_post_eq_pairSolSpace_iff N D n hne t g a).mp ha
    exact ⟨a, b', hb'⟩
  · rintro ⟨a, b', hb'⟩
    exact ⟨a, (equalizer_post_eq_pairSolSpace_iff N D n hne t g a).mpr ⟨b', hb'⟩⟩

end GenericPairFind

section GenericDemandWith

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]

theorem sigma_cast' {α : Type*} {β : α → Type*} {z : (a : α) × β a} {a : α}
    (h : z.1 = a) : z = ⟨a, h ▸ z.2⟩ := by
  rcases z with ⟨a', b⟩
  cases h
  rfl

/-- Deterministic `Demand P R x y d` built from a generic `Guide` using `pairFind` witnesses. -/
def pairDemandWith (full : Full P R x) (w : Witnesses P R x y)
    {n : ℕ} (D : (network full w).Guide) (c : (network full w).Coherent n)
    (locB : ∀ (d : Hand) (c : (vertex P R d).Center), IndexedBasis (ZMod p) (Corner c))
    {t : ℕ} (ht : 0 < t) (action : RightAction G (Fin t))
    (trans : ∀ i j, ∃ g, action.act i g = j)
    (d : Hand) (pos : Fin t → Vertex P R × Vertex P R)
    (hside : ∀ i, (pos i).1.1 = d)
    (heq : ∀ i g, (network full w).pairAction.act (pos i) g = pos (action.act i g))
    (i₀ : Fin t) (hne : ¬ D.Uniform n (pos i₀).1 (pos i₀).2)
    (hfull : Matches action (fun i j => D.pairTable n (pos i) (pos j)) = Set.univ) :
    Demand P R x y d := by
  let N := network full w
  let cCenter : Fin t → (vertex P R d).Center := fun i => (hside i) ▸ (pos i).1.2
  have hpos_eq (i : Fin t) : (pos i).1 = ⟨d, cCenter i⟩ := sigma_cast' (hside i)
  have hmem_true (g : G) (i : Fin t) : g ∈ D.pairSolutions n (pos i).1 (pos i).2 true :=
    ((show g ∈ Matches action (fun i j => D.pairTable n (pos i) (pos j)) from
      hfull.symm ▸ Set.mem_univ g) i).2
  have hmem_false (g : G) (i : Fin t) : g ∈ D.pairSolutions n (pos i).1 (pos i).2 false := by
    obtain ⟨a₁, b₁, h1⟩ := hmem_true g i
    obtain ⟨a₂, b₂, h2⟩ := hmem_true 1 (action.act i g)
    have hact := heq i g
    have hq := D.pairPass_left_quotient c (congrArg Prod.fst hact) (congrArg Prod.snd hact)
      (N.ρ.act_one _) (N.ρ.act_one _) h1 h2
    change ∃ a₀ b₀, D.PairPass n (pos i).1 (pos i).2 false g a₀ b₀
    simpa only [inv_one, mul_one] using hq
  have hne_all (i : Fin t) : ¬ D.Uniform n ⟨d, cCenter i⟩ (pos i).2 := by
    obtain ⟨g, hg⟩ := trans i₀ i
    obtain ⟨a, b, hab⟩ := hmem_false g i₀
    have hact := heq i₀ g
    rw [hg] at hact
    have hres := D.pairPass_nonuniform c (congrArg Prod.fst hact) (congrArg Prod.snd hact) hab hne
    rwa [hpos_eq i] at hres
  have harrive (i : Fin t) : Nonempty (N.Arrival n ⟨d, cCenter i⟩ (pos i).2) :=
    N.arrival_nonempty D (hne_all i)
  have hfind_src_some (i : Fin t) (g : G) :
      (pairFind N D n ⟨d, cCenter i⟩ (pos i).2 (locB d (cCenter i)).2 false g).isSome := by
    rw [pairFind_isSome N D n (harrive i)]
    have hm := hmem_false g i
    rwa [hpos_eq i] at hm
  have hfind_tgt_some (i : Fin t) :
      (pairFind N D n ⟨d, cCenter i⟩ (pos i).2 (locB d (cCenter i)).2 true 1).isSome := by
    rw [pairFind_isSome N D n (harrive i)]
    have hm := hmem_true 1 i
    rwa [hpos_eq i] at hm
  let U : ∀ (i : Fin t) (g : G), (Corner (cCenter i))ˣ := fun i g =>
    (pairFind N D n ⟨d, cCenter i⟩ (pos i).2 (locB d (cCenter i)).2 false g).get
      (hfind_src_some i g)
  let V : ∀ (i : Fin t), (Corner (cCenter i))ˣ := fun i =>
    (pairFind N D n ⟨d, cCenter i⟩ (pos i).2 (locB d (cCenter i)).2 true 1).get
      (hfind_tgt_some i)
  have hU (i : Fin t) (g : G) :
      ∃ b, D.PairPass n ⟨d, cCenter i⟩ (pos i).2 false g (U i g) b :=
    pairFind_some N D n (harrive i) (locB d (cCenter i)).2 false g (Option.some_get _).symm
  have hV (i : Fin t) :
      ∃ b, D.PairPass n ⟨d, cCenter i⟩ (pos i).2 true 1 (V i) b :=
    pairFind_some N D n (harrive i) (locB d (cCenter i)).2 true 1 (Option.some_get _).symm
  have hequiv (i : Fin t) (g : G) :
      cCenter (action.act i g) = (vertex P R d).labels.act (cCenter i) g := by
    have hact : N.ρ.act (pos i).1 g = (pos (action.act i g)).1 := congrArg Prod.fst (heq i g)
    rw [hpos_eq i, hpos_eq (action.act i g)] at hact
    exact (eq_of_heq (Sigma.mk.inj hact).2).symm
  let rules : Operators.Leaves (vertex P R d).motion action cCenter := {
    equivariance := hequiv
    K := fun i => D.equalizer n ⟨d, cCenter i⟩ (pos i).2
    proper := fun i => D.equalizer_ne_top (hne_all i)
    U := U
    V := V
    identity := fun i => by
      obtain ⟨b, hb⟩ := hU i 1
      exact D.pairPass_ratio (D.pairPass_one ⟨d, cCenter i⟩ (pos i).2) hb
    product := fun i g h => by
      obtain ⟨b1, hb1⟩ := hU i g
      obtain ⟨b2, hb2⟩ := hU (action.act i g) h
      obtain ⟨b3, hb3⟩ := hU i (g * h)
      have hact := heq i g
      have hact' := heq (action.act i g) h
      have pv : N.ρ.act ⟨d, cCenter i⟩ g = ⟨d, cCenter (action.act i g)⟩ := by
        rw [← hpos_eq i, ← hpos_eq (action.act i g)]
        exact congrArg Prod.fst hact
      have pv' : N.ρ.act ⟨d, cCenter (action.act i g)⟩ h =
          ⟨d, cCenter (action.act (action.act i g) h)⟩ := by
        rw [← hpos_eq (action.act i g), ← hpos_eq (action.act (action.act i g) h)]
        exact congrArg Prod.fst hact'
      exact D.pairPass_ratio (D.pairPass_mul c pv (congrArg Prod.snd hact) pv'
        (congrArg Prod.snd hact') hb1 hb2) hb3
    normal := fun i g a => by
      obtain ⟨b1, hb1⟩ := hU i g
      have hact := heq i g
      have pv : N.ρ.act ⟨d, cCenter i⟩ g = ⟨d, cCenter (action.act i g)⟩ := by
        rw [← hpos_eq i, ← hpos_eq (action.act i g)]
        exact congrArg Prod.fst hact
      exact D.pairPass_normal c pv (congrArg Prod.snd hact) hb1 a }
  refine
    { n := t
      pos := ht
      action := action
      trans := trans
      c := cCenter
      rules := rules
      source := fun {g p r} h i => by
        obtain ⟨b1, hb1⟩ := hU i g
        have hsat := (pass_iff full w false g h.right h.left).mp h
        have hp := D.pairPass_of_satisfies (n := n) hsat ⟨d, cCenter i⟩ (pos i).2
        have hcorr : corrections h.right h.left ⟨d, cCenter i⟩ =
            (vertex P R d).correction (cCenter i) (allowed d h) :=
          corrections_eq h ⟨d, cCenter i⟩
        change ((vertex P R d).correction (cCenter i) (allowed d h) * (U i g)⁻¹).val ∈
          D.equalizer n ⟨d, cCenter i⟩ (pos i).2
        rw [← hcorr]
        exact D.pairPass_ratio hp hb1
      target := fun {g p r} h i => by
        rw [Operators.Leaves.target_iff]
        obtain ⟨b1, hb1⟩ := hU i g
        obtain ⟨b2, hb2⟩ := hV (action.act i g)
        have hsat := (pass_iff full w true g h.right h.left).mp h
        have hp := D.pairPass_of_satisfies (n := n) hsat ⟨d, cCenter i⟩ (pos i).2
        have hcorr : corrections h.right h.left ⟨d, cCenter i⟩ =
            (vertex P R d).correction (cCenter i) (allowed d h) :=
          corrections_eq h ⟨d, cCenter i⟩
        have hact := heq i g
        have pv : N.ρ.act ⟨d, cCenter i⟩ g = ⟨d, cCenter (action.act i g)⟩ := by
          rw [← hpos_eq i, ← hpos_eq (action.act i g)]
          exact congrArg Prod.fst hact
        have hmul := D.pairPass_mul c pv (congrArg Prod.snd hact)
          (N.ρ.act_one _) (N.ρ.act_one _) hb1 hb2
        rw [mul_one] at hmul
        change ((vertex P R d).correction (cCenter i) (allowed d h) *
            ((vertex P R d).motion.mul (rules.step i g) ((vertex P R d).labels.act_one _)
              (U i g) (V (action.act i g)))⁻¹).val ∈
          D.equalizer n ⟨d, cCenter i⟩ (pos i).2
        rw [← hcorr]
        exact D.pairPass_ratio hp hmul }

theorem pairDemandWith_n (full : Full P R x) (w : Witnesses P R x y)
    {n : ℕ} (D : (network full w).Guide) (c : (network full w).Coherent n)
    (locB : ∀ (d : Hand) (c : (vertex P R d).Center), IndexedBasis (ZMod p) (Corner c))
    {t : ℕ} (ht : 0 < t) (action : RightAction G (Fin t))
    (trans : ∀ i j, ∃ g, action.act i g = j)
    (d : Hand) (pos : Fin t → Vertex P R × Vertex P R)
    (hside : ∀ i, (pos i).1.1 = d)
    (heq : ∀ i g, (network full w).pairAction.act (pos i) g = pos (action.act i g))
    (i₀ : Fin t) (hne : ¬ D.Uniform n (pos i₀).1 (pos i₀).2)
    (hfull : Matches action (fun i j => D.pairTable n (pos i) (pos j)) = Set.univ) :
    (pairDemandWith full w D c locB ht action trans d pos hside heq i₀ hne hfull).n = t := rfl

omit [Finite W] [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
private theorem finrank_corner_cast {d₁ d₂ : Hand} (h : d₁ = d₂) (e : (vertex P R d₁).Center) :
    finrank (ZMod p) (Corner (h ▸ e)) = finrank (ZMod p) (Corner e) := by
  subst h; rfl

theorem pairDemandWith_size (full : Full P R x) (w : Witnesses P R x y)
    {n : ℕ} (D : (network full w).Guide) (c : (network full w).Coherent n)
    (locB : ∀ (d : Hand) (c : (vertex P R d).Center), IndexedBasis (ZMod p) (Corner c))
    {t : ℕ} (ht : 0 < t) (action : RightAction G (Fin t))
    (trans : ∀ i j, ∃ g, action.act i g = j)
    (d : Hand) (pos : Fin t → Vertex P R × Vertex P R)
    (hside : ∀ i, (pos i).1.1 = d)
    (heq : ∀ i g, (network full w).pairAction.act (pos i) g = pos (action.act i g))
    (i₀ : Fin t) (hne : ¬ D.Uniform n (pos i₀).1 (pos i₀).2)
    (hfull : Matches action (fun i j => D.pairTable n (pos i) (pos j)) = Set.univ) :
    (pairDemandWith full w D c locB ht action trans d pos hside heq i₀ hne hfull).size =
      finrank (ZMod p) (Corner (pos i₀).1.2) := by
  let A := pairDemandWith full w D c locB ht action trans d pos hside heq i₀ hne hfull
  have hcommon : A.size = finrank (ZMod p) (Corner (A.c i₀)) := (A.common i₀).symm
  rw [hcommon]
  exact finrank_corner_cast (hside i₀) (pos i₀).1.2

end GenericDemandWith

section ConcretePairDeck

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
    {na nb : ℕ}
    (aB : Basis (Fin na) (ZMod p) P.coeff)
    (bB : Basis (Fin nb) (ZMod p) R.coeff)
    (full : Full P R x) (w : Witnesses P R x y)
    (l : List G)
    (i₀ j₀ : Fin (vertexCount aB bB))

/-- First-endpoint vertex of the oriented pair. -/
abbrev pairV0 : Vertex P R := vertexNum aB bB i₀

/-- Second-endpoint vertex of the oriented pair. -/
abbrev pairW0 : Vertex P R := vertexNum aB bB j₀

/-- Two iterated Schreier stabilizer compressions yielding generators of the pair stabilizer. -/
def pairStab1 : List G :=
  compressGenerators (Sift.stabilizerList (numberedVertexAction aB bB) i₀ l)

def pairStabList : List G :=
  compressGenerators (Sift.stabilizerList (numberedVertexAction aB bB) j₀ (pairStab1 aB bB l i₀))

private theorem numberedVertexAction_fix_iff (k : Fin (vertexCount aB bB)) (g : G) :
    (numberedVertexAction aB bB).act k g = k ↔
      (vertexAction P R).act (vertexNum aB bB k) g = vertexNum aB bB k := by
  constructor
  · intro h
    rw [← vertexNum_act, h]
  · intro h
    apply (vertexNum aB bB).injective
    rw [vertexNum_act, h]

theorem pairStabList_eq (hl : listGroup l = ⊤) :
    listGroup (pairStabList aB bB l i₀ j₀) =
      (network full w).pairAction.stabilizer (pairV0 aB bB i₀, pairW0 aB bB j₀) := by
  have h1 : listGroup (pairStab1 aB bB l i₀) =
      (numberedVertexAction aB bB).stabilizer i₀ := by
    rw [pairStab1, compressGenerators, listGroup_compressWith groupMember_spec,
      Sift.stabilizerList_correct, hl, top_inf_eq]
  rw [pairStabList, compressGenerators, listGroup_compressWith groupMember_spec,
    Sift.stabilizerList_correct, h1]
  ext g
  have hmem : g ∈ (network full w).pairAction.stabilizer (pairV0 aB bB i₀, pairW0 aB bB j₀) ↔
      (vertexAction P R).act (pairV0 aB bB i₀) g = pairV0 aB bB i₀ ∧
      (vertexAction P R).act (pairW0 aB bB j₀) g = pairW0 aB bB j₀ :=
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ => Prod.ext h1 h2⟩
  rw [hmem, Subgroup.mem_inf, RightAction.mem_stabilizer, RightAction.mem_stabilizer,
    numberedVertexAction_fix_iff aB bB i₀ g, numberedVertexAction_fix_iff aB bB j₀ g, and_comm]

theorem pairStab_index_le :
    ((network full w).pairAction.stabilizer (pairV0 aB bB i₀, pairW0 aB bB j₀)).index ≤
      (vertexCount aB bB) ^ 2 := by
  let H := (network full w).pairAction.stabilizer (pairV0 aB bB i₀, pairW0 aB bB j₀)
  let act := numberedVertexAction aB bB
  let f : G ⧸ H → Fin (vertexCount aB bB) × Fin (vertexCount aB bB) :=
    Quotient.lift (fun g : G => (act.act i₀ g⁻¹, act.act j₀ g⁻¹)) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply (s := H)).mp hrel
      have hfix (k : Fin (vertexCount aB bB))
          (hk : (vertexAction P R).act (vertexNum aB bB k) (g₁⁻¹ * g₂) = vertexNum aB bB k) :
          act.act k g₁⁻¹ = act.act k g₂⁻¹ := by
        have h1 : act.act k (g₁⁻¹ * g₂) = k :=
          (numberedVertexAction_fix_iff aB bB k (g₁⁻¹ * g₂)).mpr hk
        have he := congrArg (fun z => act.act z g₂⁻¹) h1
        simpa only [← act.act_mul, mul_assoc, mul_inv_cancel, mul_one] using he
      exact Prod.ext (hfix i₀ (congrArg Prod.fst hmem)) (hfix j₀ (congrArg Prod.snd hmem)))
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep a
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep b
    apply Quotient.sound
    change (QuotientGroup.leftRel H) g₁ g₂
    rw [QuotientGroup.leftRel_apply]
    have hfix (k : Fin (vertexCount aB bB))
        (hk : act.act k g₁⁻¹ = act.act k g₂⁻¹) :
        (vertexAction P R).act (vertexNum aB bB k) (g₁⁻¹ * g₂) = vertexNum aB bB k := by
      have h1 : act.act k (g₁⁻¹ * g₂) = k := by
        rw [act.act_mul, hk, ← act.act_mul, inv_mul_cancel, act.act_one]
      exact (numberedVertexAction_fix_iff aB bB k (g₁⁻¹ * g₂)).mp h1
    exact Prod.ext (hfix i₀ (congrArg Prod.fst hab)) (hfix j₀ (congrArg Prod.snd hab))
  rw [Subgroup.index_eq_card]
  have hle := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_prod, Nat.card_fin, sq] using hle

variable [Finite G] (hl : listGroup l = ⊤)

/-- Explicit numbered cover of the pair orbit of `(pairV0, pairW0)`. -/
def pairDeck : Deck G :=
  Deck.build l hl ((network full w).pairAction.stabilizer (pairV0 aB bB i₀, pairW0 aB bB j₀))
    (pairStabList aB bB l i₀ j₀) (pairStabList_eq aB bB full w l i₀ j₀ hl)
    ((vertexCount aB bB) ^ 2) (pairStab_index_le aB bB full w i₀ j₀)

/-- Pair of vertices corresponding to row `i` of `pairDeck`. -/
def pairAt (i : (pairDeck aB bB full w l i₀ j₀ hl).Index) : Vertex P R × Vertex P R :=
  (network full w).pairAction.act (pairV0 aB bB i₀, pairW0 aB bB j₀)
    ((pairDeck aB bB full w l i₀ j₀ hl).rep i)

theorem pairAt_equivariant (i : (pairDeck aB bB full w l i₀ j₀ hl).Index) (g : G) :
    (network full w).pairAction.act (pairAt aB bB full w l i₀ j₀ hl i) g =
      pairAt aB bB full w l i₀ j₀ hl
        ((pairDeck aB bB full w l i₀ j₀ hl).action.act i g) := by
  let D := pairDeck aB bB full w l i₀ j₀ hl
  have hmem : D.rep i * g * (D.rep (D.action.act i g))⁻¹ ∈
      (network full w).pairAction.stabilizer (pairV0 aB bB i₀, pairW0 aB bB j₀) :=
    (D.move_iff i (D.action.act i g) g).mp rfl
  have he := congrArg (fun q => (network full w).pairAction.act q (D.rep (D.action.act i g))) hmem
  simpa only [pairAt, ← (network full w).pairAction.act_mul, mul_assoc, inv_mul_cancel, mul_one] using he

theorem pairAt_injective : Function.Injective (pairAt aB bB full w l i₀ j₀ hl) := by
  intro i₁ i₂ heq
  let D := pairDeck aB bB full w l i₀ j₀ hl
  have hmem : D.rep i₁ * (D.rep i₂)⁻¹ ∈
      (network full w).pairAction.stabilizer (pairV0 aB bB i₀, pairW0 aB bB j₀) := by
    change (network full w).pairAction.act (pairV0 aB bB i₀, pairW0 aB bB j₀)
      (D.rep i₁ * (D.rep i₂)⁻¹) = (pairV0 aB bB i₀, pairW0 aB bB j₀)
    rw [(network full w).pairAction.act_mul]
    change (network full w).pairAction.act (pairAt aB bB full w l i₀ j₀ hl i₁) (D.rep i₂)⁻¹ = _
    rw [heq]
    change (network full w).pairAction.act
      ((network full w).pairAction.act (pairV0 aB bB i₀, pairW0 aB bB j₀) (D.rep i₂))
      (D.rep i₂)⁻¹ = _
    rw [← (network full w).pairAction.act_mul, mul_inv_cancel, (network full w).pairAction.act_one]
  have hcos : atCoset D.J (D.rep i₁) = atCoset D.J (D.rep i₂) :=
    (cosets_iff D.J (D.rep i₁) (D.rep i₂)).mpr hmem
  rw [D.rep_eq i₁, D.rep_eq i₂] at hcos
  exact D.roster.injective hcos

omit [Finite G] in
private theorem deck_exists_one' (D : Deck G) : ∃ r : D.Index, D.rep r ∈ D.J := by
  have h1 : atCoset D.J 1 ∈ D.roster.points := D.complete (atCoset D.J 1)
  obtain ⟨r, hr⟩ := List.get_of_mem h1
  refine ⟨r, ?_⟩
  have hcos : atCoset D.J (D.rep r) = atCoset D.J 1 := (D.rep_eq r).trans hr
  have h := (cosets_iff D.J (D.rep r) 1).mp hcos
  simpa only [inv_one, mul_one] using h

theorem pairAt_first :
    ∃ r : (pairDeck aB bB full w l i₀ j₀ hl).Index,
      pairAt aB bB full w l i₀ j₀ hl r = (pairV0 aB bB i₀, pairW0 aB bB j₀) :=
  deck_exists_one' (pairDeck aB bB full w l i₀ j₀ hl)

omit [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] [Finite G] in
private theorem vertexAction_side (v : Vertex P R) (g : G) :
    ((vertexAction P R).act v g).1 = v.1 := by
  rcases v with ⟨_ | _, _⟩ <;> rfl

theorem pairAt_side (i : (pairDeck aB bB full w l i₀ j₀ hl).Index) :
    (pairAt aB bB full w l i₀ j₀ hl i).1.1 = (pairV0 aB bB i₀).1 :=
  vertexAction_side (pairV0 aB bB i₀) ((pairDeck aB bB full w l i₀ j₀ hl).rep i)

theorem pairAt_stabilizer (i : (pairDeck aB bB full w l i₀ j₀ hl).Index) :
    (pairDeck aB bB full w l i₀ j₀ hl).action.stabilizer i =
      (network full w).pairAction.stabilizer (pairAt aB bB full w l i₀ j₀ hl i) := by
  ext g
  simp only [RightAction.mem_stabilizer]
  constructor
  · intro h
    rw [pairAt_equivariant, h]
  · intro h
    apply pairAt_injective aB bB full w l i₀ j₀ hl
    rw [← pairAt_equivariant, h]

theorem pairDeck_size_pos : 0 < (pairDeck aB bB full w l i₀ j₀ hl).size := by
  rw [(pairDeck aB bB full w l i₀ j₀ hl).index]
  exact Subgroup.index_pos

theorem pairDeck_trans (i j : (pairDeck aB bB full w l i₀ j₀ hl).Index) :
    ∃ g : G, (pairDeck aB bB full w l i₀ j₀ hl).action.act i g = j := by
  let D := pairDeck aB bB full w l i₀ j₀ hl
  refine ⟨(D.rep i)⁻¹ * D.rep j, ?_⟩
  rw [D.move_iff]
  have h1 : D.rep i * ((D.rep i)⁻¹ * D.rep j) * (D.rep j)⁻¹ = 1 := by
    simp only [mul_inv_cancel_left, mul_inv_cancel]
  rw [h1]
  exact D.J.one_mem

theorem pairDeck_size_eq :
    (pairDeck aB bB full w l i₀ j₀ hl).size =
      Nat.card ((network full w).pairOrbit (pairV0 aB bB i₀, pairW0 aB bB j₀)) := by
  let D := pairDeck aB bB full w l i₀ j₀ hl
  let f : D.Index → (network full w).pairOrbit (pairV0 aB bB i₀, pairW0 aB bB j₀) :=
    fun i => ⟨pairAt aB bB full w l i₀ j₀ hl i, ⟨D.rep i, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun _ _ h => pairAt_injective aB bB full w l i₀ j₀ hl (congrArg Subtype.val h), ?_⟩
    rintro ⟨p, ⟨g, rfl⟩⟩
    obtain ⟨r, hr⟩ := pairAt_first aB bB full w l i₀ j₀ hl
    refine ⟨D.action.act r g, Subtype.ext ?_⟩
    change pairAt aB bB full w l i₀ j₀ hl (D.action.act r g) =
      (network full w).pairAction.act (pairV0 aB bB i₀, pairW0 aB bB j₀) g
    rw [← pairAt_equivariant, hr]
  rw [← Fintype.card_fin D.size, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective f hbij)

section DeterministicDemand

variable (n : ℕ)

/-- Observable fullness predicate for the pair-orbit comparison table. -/
def PairTableFull : Prop :=
  ∀ i : (pairDeck aB bB full w l i₀ j₀ hl).Index,
    (1 ∈ (bfsGuide aB bB full w).pairSolutions n
      (pairAt aB bB full w l i₀ j₀ hl i).1 (pairAt aB bB full w l i₀ j₀ hl i).2 true) ∧
    ∀ g ∈ l,
      g ∈ (bfsGuide aB bB full w).pairSolutions n
        (pairAt aB bB full w l i₀ j₀ hl i).1 (pairAt aB bB full w l i₀ j₀ hl i).2 false

theorem pairTableFull_iff (c : (network full w).Coherent n) :
    PairTableFull aB bB full w l i₀ j₀ hl n ↔
      Matches (pairDeck aB bB full w l i₀ j₀ hl).action
        (fun i j => (bfsGuide aB bB full w).pairTable n
          (pairAt aB bB full w l i₀ j₀ hl i) (pairAt aB bB full w l i₀ j₀ hl j)) = Set.univ := by
  rw [(bfsGuide aB bB full w).pairTable_full_iff c (pairDeck aB bB full w l i₀ j₀ hl).action
    (pairAt aB bB full w l i₀ j₀ hl) (pairAt_equivariant aB bB full w l i₀ j₀ hl) l hl]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, fun g hg i => (h i).2 g hg⟩
  · rintro ⟨ht, hs⟩ i
    exact ⟨ht i, fun g hg => hs g hg i⟩

omit [Finite W] [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] [Finite G] in
/-- Dimension of the corner at vertex `v`. -/
def vertexCornerDim (v : Vertex P R) : ℕ := finrank (ZMod p) (Corner v.2)

omit [Finite W] [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] [Finite G] in
private theorem finrank_corner_of_eq {v₁ v₂ : Vertex P R} (h : v₁ = v₂) :
    finrank (ZMod p) (Corner v₁.2) = vertexCornerDim v₂ := by
  subst h; rfl

/-- Deterministic `Demand P R x y d` built on `pairDeck` using `Common.find` witnesses. -/
def pairDemandDet
    (locB : ∀ (d : Hand) (c : (vertex P R d).Center), IndexedBasis (ZMod p) (Corner c))
    (c : (network full w).Coherent n)
    (hne : ¬ (bfsGuide aB bB full w).Uniform n (pairV0 aB bB i₀) (pairW0 aB bB j₀))
    (hfull : PairTableFull aB bB full w l i₀ j₀ hl n) :
    Demand P R x y (pairV0 aB bB i₀).1 :=
  let r₀ := (pairAt_first aB bB full w l i₀ j₀ hl).choose
  let hr₀ := (pairAt_first aB bB full w l i₀ j₀ hl).choose_spec
  pairDemandWith full w (bfsGuide aB bB full w) c locB
    (pairDeck_size_pos aB bB full w l i₀ j₀ hl)
    (pairDeck aB bB full w l i₀ j₀ hl).action
    (pairDeck_trans aB bB full w l i₀ j₀ hl)
    (pairV0 aB bB i₀).1
    (pairAt aB bB full w l i₀ j₀ hl)
    (pairAt_side aB bB full w l i₀ j₀ hl)
    (pairAt_equivariant aB bB full w l i₀ j₀ hl)
    r₀ (by rw [hr₀]; exact hne)
    ((pairTableFull_iff aB bB full w l i₀ j₀ hl n c).mp hfull)

theorem pairDemandDet_size_eq
    (locB : ∀ (d : Hand) (c : (vertex P R d).Center), IndexedBasis (ZMod p) (Corner c))
    (c : (network full w).Coherent n)
    (hne : ¬ (bfsGuide aB bB full w).Uniform n (pairV0 aB bB i₀) (pairW0 aB bB j₀))
    (hfull : PairTableFull aB bB full w l i₀ j₀ hl n) :
    (pairDemandDet aB bB full w l i₀ j₀ hl n locB c hne hfull).size =
      vertexCornerDim (pairV0 aB bB i₀) := by
  dsimp only [pairDemandDet]
  rw [pairDemandWith_size]
  exact finrank_corner_of_eq (congrArg Prod.fst (pairAt_first aB bB full w l i₀ j₀ hl).choose_spec)

theorem pairDemandDet_sq_bound
    {V : Submodule (ZMod p) W} (hV : Invariant P R V) (hx : x ∈ V)
    (locB : ∀ (d : Hand) (c : (vertex P R d).Center), IndexedBasis (ZMod p) (Corner c))
    (c : (network full w).Coherent n)
    (hne : ¬ (bfsGuide aB bB full w).Uniform n (pairV0 aB bB i₀) (pairW0 aB bB j₀))
    (hle : Nat.card ((network full w).vertexOrbit (pairV0 aB bB i₀)) ≤
      Nat.card ((network full w).vertexOrbit (pairW0 aB bB j₀)))
    (hfull : PairTableFull aB bB full w l i₀ j₀ hl n) :
    (pairDemandDet aB bB full w l i₀ j₀ hl n locB c hne hfull).n *
      (pairDemandDet aB bB full w l i₀ j₀ hl n locB c hne hfull).size ^ 2 ≤
        finrank (ZMod p) V ^ 2 := by
  let _ : Module.Finite (ZMod p) W := Module.Finite.of_finite
  have hn : (pairDemandDet aB bB full w l i₀ j₀ hl n locB c hne hfull).n =
      Nat.card ((network full w).pairOrbit (pairV0 aB bB i₀, pairW0 aB bB j₀)) := by
    dsimp only [pairDemandDet]
    rw [pairDemandWith_n]
    exact pairDeck_size_eq aB bB full w l i₀ j₀ hl
  rw [hn, pairDemandDet_size_eq]
  exact pair_corner_sq_le hV hx full w (bfsGuide aB bB full w) c hne hle

theorem pairDemandDet_two_le
    {V : Submodule (ZMod p) W} (hV : Invariant P R V) (hx : x ∈ V)
    (locB : ∀ (d : Hand) (c : (vertex P R d).Center), IndexedBasis (ZMod p) (Corner c))
    (c : (network full w).Coherent n)
    (hne : ¬ (bfsGuide aB bB full w).Uniform n (pairV0 aB bB i₀) (pairW0 aB bB j₀))
    (hfull : PairTableFull aB bB full w l i₀ j₀ hl n) :
    2 * (pairDemandDet aB bB full w l i₀ j₀ hl n locB c hne hfull).size ≤
      finrank (ZMod p) V := by
  let _ : Module.Finite (ZMod p) W := Module.Finite.of_finite
  rw [pairDemandDet_size_eq]
  exact two_mul_corner_le_finrank hV hx full w (bfsGuide aB bB full w) c hne

end DeterministicDemand

end ConcretePairDeck

end GI.Auxiliary.SingleExponential.Operators.Paths
