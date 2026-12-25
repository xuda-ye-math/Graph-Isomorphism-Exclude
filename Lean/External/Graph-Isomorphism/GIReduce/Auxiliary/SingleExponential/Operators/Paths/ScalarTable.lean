module

public import GIReduce.Auxiliary.SingleExponential.Operators.Paths.Network
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Deck
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Restrict
public import GIReduce.Auxiliary.SingleExponential.Operators.Assembly
public import GIReduce.Table.Entries
public import GITheory.Auxiliary.SingleExponential.Operators.Simple

@[expose] public section

/-!
# Equal-maps scalar comparison table via the second derived subgroup

When all arrivals at the first failing BFS layer induce identical algebra
identifications, a genuine comparison must satisfy the scalar ratio equation
`srcRatio op₁ g = pull_g (tgtRatio op₂)⁻¹` on every option pair `op₁` moving
to `op₂`. On the stabilizer `H` of an option pair `op₀`, the center
automorphism homomorphism lands in a commutative group, so `H'` lies in its
kernel, and on `H'` the source-ratio cocycle becomes a homomorphism into the
abelian group of central units, so `H''` acts trivially on central elements
and has trivial source ratio. Hence every table cell on the orbit of `op₀`
(size at most `V^4`) is invariant under left multiplication by `H''`, and
`[H : H''] ≤ 2 ^ (4 * s)` yields a polynomial-in-`2^s, V` compatible
`Tables.Input G` containing all solutions and proper at a failing option pair.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Ideals Aggregate Module
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch
open GI.Position.Batches GI.Position.BudgetTest GI.Tables GI.Sift
open scoped commutatorElement

section GenericScalarTable

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {N : Network F G I C} {n : ℕ} (D : N.Guide)

/-- Scalar ratio condition for `g` moving option pair `op₁` to `op₂`. -/
def scalarCond (op₁ op₂ : Network.Guide.OptionPair N n) (g : G)
    (h : (Network.Guide.optionAction N n).act op₁ g = op₂) : Prop :=
  D.srcRatio op₁.2.1 op₁.2.2 g =
    Arc.unitMap (N.M.pull (congrArg (fun p => p.1.2) h)) (D.tgtRatio op₂.2.1 op₂.2.2)⁻¹

/-- Compatible comparison table on option pairs in the equal-maps case. -/
def scalarTable (op₁ op₂ : Network.Guide.OptionPair N n) : Set G :=
  {g | ∃ h : (Network.Guide.optionAction N n).act op₁ g = op₂, scalarCond D op₁ op₂ g h}

/-- Stabilizer of an option pair under `optionAction`. -/
abbrev opStab (N : Network F G I C) (n : ℕ) (op : Network.Guide.OptionPair N n) : Subgroup G :=
  (Network.Guide.optionAction N n).stabilizer op

/-- First derived subgroup `H'` of `opStab`. -/
abbrev opFirstDerived (N : Network F G I C) (n : ℕ) (op : Network.Guide.OptionPair N n) :
    Subgroup (opStab N n op) :=
  commutator (opStab N n op)

/-- Second derived subgroup `H''` of `opStab`. -/
abbrev opSecondDerived (N : Network F G I C) (n : ℕ) (op : Network.Guide.OptionPair N n) :
    Subgroup (opStab N n op) :=
  (commutator (opFirstDerived N n op)).map (opFirstDerived N n op).subtype

variable {D} (c : N.Coherent n) (same : ∀ i j, D.Uniform n i j)

private theorem pull_comp_central {i j k : I} {g h : G}
    (p : N.ρ.act i g = j) (q : N.ρ.act j h = k) (u : (C k)ˣ)
    (hu : u.val ∈ Subalgebra.center F (C k)) :
    Arc.unitMap (N.M.pull (Operators.chain p q)) u =
      Arc.unitMap (N.M.pull p) (Arc.unitMap (N.M.pull q) u) := by
  apply Units.ext
  change N.M.pull (Operators.chain p q) u.val = N.M.pull p (N.M.pull q u.val)
  have hpc := N.M.pull_comp p q u.val
  have hcz : N.M.pull (Operators.chain p q) u.val ∈ Subalgebra.center F (C i) :=
    (Network.algEquiv_mem_center (N.M.pull (Operators.chain p q))).mpr hu
  have hcomm := (Subalgebra.mem_center_iff (R := F)).mp hcz (N.M.twist p q).val
  rw [hcomm] at hpc
  have hmul := congrArg (· * ((N.M.twist p q)⁻¹).val) hpc
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hmul.symm

private theorem pull_one_central {i : I} (p : N.ρ.act i 1 = i) (u : (C i)ˣ)
    (hu : u.val ∈ Subalgebra.center F (C i)) :
    Arc.unitMap (N.M.pull p) u = u := by
  apply Units.ext
  change N.M.pull p u.val = u.val
  exact congrArg Subtype.val (N.pullCenter_one i ⟨u.val, hu⟩)

private theorem pull_inv_cancel_central {i j : I} {g : G}
    (p : N.ρ.act i g = j) (q : N.ρ.act j g⁻¹ = i) (u : (C i)ˣ)
    (hu : u.val ∈ Subalgebra.center F (C i)) :
    Arc.unitMap (N.M.pull p) (Arc.unitMap (N.M.pull q) u) = u := by
  have hc := pull_comp_central p q u hu
  have hg : g * g⁻¹ = 1 := mul_inv_cancel g
  have htr : ∀ (k : G) (_ : k = 1) (r : N.ρ.act i k = i),
      Arc.unitMap (N.M.pull r) u = u := by
    rintro _ rfl r
    exact pull_one_central r u hu
  rw [← hc]
  exact htr (g * g⁻¹) hg (Operators.chain p q)

include c same in
private theorem srcRatio_move {op₁ op₂ : Network.Guide.OptionPair N n} {g h : G}
    (e : (Network.Guide.optionAction N n).act op₁ g = op₂) :
    D.srcRatio op₁.2.1 op₁.2.2 (g * h) =
      D.srcRatio op₁.2.1 op₁.2.2 g *
        Arc.unitMap (N.M.pull (congrArg (fun p => p.1.2) e)) (D.srcRatio op₂.2.1 op₂.2.2 h) := by
  subst e
  exact D.srcRatio_mul c same op₁.2.1 op₁.2.2 g h

include c same in
theorem solutions_subset_scalarTable :
    N.solutions true ⊆ Matches (Network.Guide.optionAction N n) (scalarTable D) := by
  intro g hg op
  refine ⟨rfl, ?_⟩
  exact D.solution_ratio c same hg rfl rfl op.2.1 op.2.2

include c same in
theorem scalarTable_compatible :
    Compatible (Network.Guide.optionAction N n) (scalarTable D) where
  moves _ _ _ hg := hg.1
  ternary := by
    intro op₁ op₂ op₃ op₄ g₁ g₂ g₃ ⟨h1, c1⟩ ⟨h2, c2⟩ ⟨h3, c3⟩
    -- h1 : act op₁ g₁ = op₃, h2 : act op₂ g₂ = op₃, h3 : act op₂ g₃ = op₄
    have hinv : (Network.Guide.optionAction N n).act op₃ g₂⁻¹ = op₂ := by
      rw [← h2, (Network.Guide.optionAction N n).act_inv]
    have hact : (Network.Guide.optionAction N n).act op₁ (g₁ * g₂⁻¹ * g₃) = op₄ := by
      rw [(Network.Guide.optionAction N n).act_mul, (Network.Guide.optionAction N n).act_mul,
        h1, hinv, h3]
    refine ⟨hact, ?_⟩
    have hc_t3 : ((D.tgtRatio op₃.2.1 op₃.2.2)⁻¹).val ∈ Subalgebra.center F (C op₃.1.2) := by
      have hsrc_c := D.srcRatio_central c same op₁.2.1 op₁.2.2 g₁
      rw [c1] at hsrc_c
      exact (Network.algEquiv_mem_center (N.M.pull (congrArg (fun p => p.1.2) h1))).mp hsrc_c
    have hc_t4 : ((D.tgtRatio op₄.2.1 op₄.2.2)⁻¹).val ∈ Subalgebra.center F (C op₄.1.2) := by
      have hsrc_c := D.srcRatio_central c same op₂.2.1 op₂.2.2 g₃
      rw [c3] at hsrc_c
      exact (Network.algEquiv_mem_center (N.M.pull (congrArg (fun p => p.1.2) h3))).mp hsrc_c
    have hsrc_inv : D.srcRatio op₃.2.1 op₃.2.2 g₂⁻¹ = D.tgtRatio op₃.2.1 op₃.2.2 := by
      have h1' : D.srcRatio op₂.2.1 op₂.2.2 (g₂ * g₂⁻¹) = 1 := by
        rw [mul_inv_cancel]; exact D.srcRatio_one same _ _
      rw [srcRatio_move c same h2, c2, ← map_mul] at h1'
      have hval : N.M.pull (congrArg (fun p => p.1.2) h2)
          ((D.tgtRatio op₃.2.1 op₃.2.2)⁻¹ * D.srcRatio op₃.2.1 op₃.2.2 g₂⁻¹).val =
          N.M.pull (congrArg (fun p => p.1.2) h2) 1 := by
        rw [map_one]
        exact congrArg Units.val h1'
      exact (inv_mul_eq_one.mp
        (Units.ext ((N.M.pull (congrArg (fun p => p.1.2) h2)).injective hval))).symm
    have h12 : (Network.Guide.optionAction N n).act op₁ (g₁ * g₂⁻¹) = op₂ := by
      rw [(Network.Guide.optionAction N n).act_mul, h1, hinv]
    rw [scalarCond, srcRatio_move c same h12, srcRatio_move c same h1, c1, hsrc_inv, c3,
      ← map_mul, inv_mul_cancel, map_one, one_mul,
      ← pull_comp_central (congrArg (fun p => p.1.2) h12) (congrArg (fun p => p.1.2) h3) _ hc_t4]

include c same in
theorem scalarTable_secondDerived_invariant [∀ i, IsSimpleRing (C i)] [∀ i, Finite (C i)]
    (op₀ op₂ : Network.Guide.OptionPair N n)
    {h : opStab N n op₀} (hh : h ∈ opSecondDerived N n op₀) (t : G) :
    h.val * t ∈ scalarTable D op₀ op₂ ↔ t ∈ scalarTable D op₀ op₂ := by
  have h2 (g : opStab N n op₀) : N.ρ.act op₀.1.2 g.val = op₀.1.2 :=
    congrArg (fun p => p.1.2) g.property
  let Z := Subalgebra.center F (C op₀.1.2)
  have hZcomm : IsMulCommutative (Z ≃ₐ[F] Z) :=
    Network.center_algEquiv_comm (F := F) (A := C op₀.1.2)
  let aut : opStab N n op₀ →* (Z ≃ₐ[F] Z) := {
    toFun := fun g => N.pullCenter (h2 g)
    map_one' := AlgEquiv.ext (N.pullCenter_one op₀.1.2)
    map_mul' := fun g k => AlgEquiv.ext fun z => (N.pullCenter_comp (h2 g) (h2 k) z).symm }
  have hH1_le : opFirstDerived N n op₀ ≤ aut.ker := by
    rw [opFirstDerived, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change ⁅a, b⁆ ∈ aut.ker
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
      hZcomm.is_comm.comm (aut a) (aut b), mul_inv_cancel_right, mul_inv_cancel]
  let coc : aut.ker →* Zˣ := {
    toFun := fun g => D.srcCenter c same op₀.2.1 op₀.2.2 g.val.val
    map_one' := D.srcCenter_one c same op₀.2.1 op₀.2.2
    map_mul' := fun g k => by
      apply Units.ext; apply Subtype.ext
      change (D.srcRatio op₀.2.1 op₀.2.2 (g.val.val * k.val.val)).val = _
      rw [srcRatio_move c same g.val.property]
      have hker : N.pullCenter (h2 g.val) = 1 := g.property
      have hc := D.srcRatio_central c same op₀.2.1 op₀.2.2 k.val.val
      have hpull : (Arc.unitMap (N.M.pull (h2 g.val)) (D.srcRatio op₀.2.1 op₀.2.2 k.val.val)).val =
          (D.srcRatio op₀.2.1 op₀.2.2 k.val.val).val :=
        congrArg (fun f : Z ≃ₐ[F] Z => (f ⟨_, hc⟩).val) hker
      change (D.srcRatio op₀.2.1 op₀.2.2 g.val.val).val * _ = _
      rw [hpull]
      rfl }
  have hH2_triv (x : opStab N n op₀) (hx : x ∈ opSecondDerived N n op₀) :
      N.pullCenter (h2 x) = 1 ∧ D.srcRatio op₀.2.1 op₀.2.2 x.val = 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hpull1 : N.pullCenter (h2 y.val) = 1 := hH1_le y.property
    refine ⟨hpull1, ?_⟩
    let emb : opFirstDerived N n op₀ →* aut.ker := Subgroup.inclusion hH1_le
    have hker_comm : commutator (opFirstDerived N n op₀) ≤ (coc.comp emb).ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      change ⁅a, b⁆ ∈ (coc.comp emb).ker
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm ((coc.comp emb) a) ((coc.comp emb) b), mul_inv_cancel_right, mul_inv_cancel]
    have hy0 : coc (emb y) = 1 := hker_comm hy
    exact Units.ext (congrArg (fun u : Zˣ => u.val.val) hy0)
  have step (x : opStab N n op₀) (hx : x ∈ opSecondDerived N n op₀) (s : G)
      (hs : s ∈ scalarTable D op₀ op₂) : x.val * s ∈ scalarTable D op₀ op₂ := by
    obtain ⟨hsact, hsc⟩ := hs
    obtain ⟨hpull1, hsrc1⟩ := hH2_triv x hx
    have hact : (Network.Guide.optionAction N n).act op₀ (x.val * s) = op₂ := by
      rw [(Network.Guide.optionAction N n).act_mul, x.property, hsact]
    refine ⟨hact, ?_⟩
    rw [scalarCond, srcRatio_move c same x.property, hsrc1, one_mul]
    have hc_s : (D.srcRatio op₀.2.1 op₀.2.2 s).val ∈ Z :=
      D.srcRatio_central c same op₀.2.1 op₀.2.2 s
    have hpull_s : Arc.unitMap (N.M.pull (h2 x)) (D.srcRatio op₀.2.1 op₀.2.2 s) =
        D.srcRatio op₀.2.1 op₀.2.2 s := by
      apply Units.ext
      exact congrArg (fun f : Z ≃ₐ[F] Z => (f ⟨_, hc_s⟩).val) hpull1
    rw [hpull_s, hsc]
    have hc_t2 : ((D.tgtRatio op₂.2.1 op₂.2.2)⁻¹).val ∈ Subalgebra.center F (C op₂.1.2) := by
      rw [hsc] at hc_s
      exact (Network.algEquiv_mem_center (N.M.pull (congrArg (fun p => p.1.2) hsact))).mp hc_s
    have hcomp := pull_comp_central (h2 x) (congrArg (fun p => p.1.2) hsact)
      (D.tgtRatio op₂.2.1 op₂.2.2)⁻¹ hc_t2
    rw [hcomp]
    have hc_pt : (Arc.unitMap (N.M.pull (congrArg (fun p => p.1.2) hsact))
        (D.tgtRatio op₂.2.1 op₂.2.2)⁻¹).val ∈ Z := by
      rw [← hsc]; exact D.srcRatio_central c same op₀.2.1 op₀.2.2 s
    apply Units.ext
    exact (congrArg (fun f : Z ≃ₐ[F] Z => (f ⟨_, hc_pt⟩).val) hpull1).symm
  constructor
  · intro hht
    have hback := step h⁻¹ ((opSecondDerived N n op₀).inv_mem hh) (h.val * t) hht
    simpa only [Subgroup.coe_inv, inv_mul_cancel_left] using hback
  · exact step h hh t

theorem opSecondDerived_index {X : Type} [Fintype X]
    (op₀ : Network.Guide.OptionPair N n)
    (π : G →* Equiv.Perm X) (hinj : Function.Injective π) :
    (opSecondDerived N n op₀).index ≤ 2 ^ (4 * Fintype.card X) := by
  let _ := Finite.of_injective π hinj
  rw [opSecondDerived, Subgroup.index_map_subtype]
  have h1 : (opFirstDerived N n op₀).index ≤ 2 ^ (2 * Fintype.card X) :=
    Operators.Escape.derived_index (π.comp (opStab N n op₀).subtype)
      (hinj.comp (opStab N n op₀).subtype_injective)
  have h2 : (commutator (opFirstDerived N n op₀)).index ≤ 2 ^ (2 * Fintype.card X) :=
    Operators.Escape.derived_index
      (π.comp ((opStab N n op₀).subtype.comp (opFirstDerived N n op₀).subtype))
      (hinj.comp ((opStab N n op₀).subtype_injective.comp (opFirstDerived N n op₀).subtype_injective))
  refine (Nat.mul_le_mul h2 h1).trans_eq ?_
  rw [← pow_add, ← Nat.add_mul]

include same in
theorem scalarTable_ne_univ_of_fails {l : List G}
    {m : ℕ} {ρ : RightAction G (Fin m)}
    (pos : Fin m → Network.Guide.OptionPair N n)
    (i₀ : Fin m) (hfail : FailsOptionPair N D l (pos i₀)) :
    Matches ρ (fun i j => scalarTable D (pos i) (pos j)) ≠ Set.univ := by
  intro hfull
  have hmem (g : G) (i : Fin m) : g ∈ scalarTable D (pos i) (pos (ρ.act i g)) :=
    (hfull.symm ▸ Set.mem_univ g) i
  have htgt_one (i : Fin m) : D.tgtRatio (pos i).2.1 (pos i).2.2 = 1 := by
    obtain ⟨hact, hc⟩ := hmem 1 i
    rw [scalarCond, D.srcRatio_one same] at hc
    have hact1 : pos (ρ.act i 1) = pos i := congrArg pos (ρ.act_one i)
    have ht : ∀ (op' : Network.Guide.OptionPair N n) (_ : op' = pos i)
        (h : (Network.Guide.optionAction N n).act (pos i) 1 = op'),
        (1 : (C (pos i).1.2)ˣ) =
          Arc.unitMap (N.M.pull (congrArg (fun p => p.1.2) h)) (D.tgtRatio op'.2.1 op'.2.2)⁻¹ →
        D.tgtRatio (pos i).2.1 (pos i).2.2 = 1 := by
      rintro _ rfl h h1
      have hval : N.M.pull (congrArg (fun p => p.1.2) h) ((D.tgtRatio (pos i).2.1 (pos i).2.2)⁻¹).val =
          N.M.pull (congrArg (fun p => p.1.2) h) 1 := by
        rw [map_one]
        exact (congrArg Units.val h1).symm
      exact inv_eq_one.mp (Units.ext ((N.M.pull (congrArg (fun p => p.1.2) h)).injective hval))
    exact ht (pos (ρ.act i 1)) hact1 hact hc
  rcases hfail with htgt | ⟨g, _, hsrc⟩
  · have h1 := htgt_one i₀
    rw [Network.Guide.tgtRatio] at h1
    exact htgt (mul_inv_eq_one.mp h1)
  · obtain ⟨hact, hc⟩ := hmem g i₀
    rw [scalarCond, htgt_one (ρ.act i₀ g), inv_one, map_one, Network.Guide.srcRatio] at hc
    exact hsrc (inv_mul_eq_one.mp hc).symm

end GenericScalarTable

section ConcreteScalarTable

variable {p s : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
    {na nb : ℕ}
    (aB : Basis (Fin na) (ZMod p) P.coeff)
    (bB : Basis (Fin nb) (ZMod p) R.coeff)
    (full : Full P R x) (w : Witnesses P R x y)
    {n : ℕ} (l : List G)
    (op₀ : Network.Guide.OptionPair (network full w) n)

/-- Coordinate indices `(i, j, k₁, k₂)` of an option pair in `Fin (vertexCount aB bB)`. -/
def opIdx1 : Fin (vertexCount aB bB) := (vertexNum aB bB).symm op₀.1.1
def opIdx2 : Fin (vertexCount aB bB) := (vertexNum aB bB).symm op₀.1.2
def opIdx3 : Fin (vertexCount aB bB) := (vertexNum aB bB).symm op₀.2.1.val
def opIdx4 : Fin (vertexCount aB bB) := (vertexNum aB bB).symm op₀.2.2.val

/-- Four iterated Schreier stabilizer compressions yielding generators of `opStab`. -/
def opStab1 : List G :=
  compressGenerators (Sift.stabilizerList (numberedVertexAction aB bB) (opIdx1 aB bB full w op₀) l)

def opStab2 : List G :=
  compressGenerators (Sift.stabilizerList (numberedVertexAction aB bB) (opIdx2 aB bB full w op₀)
    (opStab1 aB bB full w l op₀))

def opStab3 : List G :=
  compressGenerators (Sift.stabilizerList (numberedVertexAction aB bB) (opIdx3 aB bB full w op₀)
    (opStab2 aB bB full w l op₀))

def opStabList : List G :=
  compressGenerators (Sift.stabilizerList (numberedVertexAction aB bB) (opIdx4 aB bB full w op₀)
    (opStab3 aB bB full w l op₀))

private theorem optionPair_mk_eq {p1 p2 : Vertex P R × Vertex P R}
    (a1 b1 : (network full w).Arrival n p1.1 p1.2)
    (a2 b2 : (network full w).Arrival n p2.1 p2.2)
    (hp : p1 = p2) (ha : a1.val = a2.val) (hb : b1.val = b2.val) :
    (⟨p1, a1, b1⟩ : Network.Guide.OptionPair (network full w) n) = ⟨p2, a2, b2⟩ := by
  subst hp
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb)))

theorem opStabList_eq (hl : listGroup l = ⊤) :
    listGroup (opStabList aB bB full w l op₀) = opStab (network full w) n op₀ := by
  have h1 : listGroup (opStab1 aB bB full w l op₀) =
      (numberedVertexAction aB bB).stabilizer (opIdx1 aB bB full w op₀) := by
    rw [opStab1, compressGenerators, listGroup_compressWith groupMember_spec,
      Sift.stabilizerList_correct, hl, top_inf_eq]
  have h2 : listGroup (opStab2 aB bB full w l op₀) =
      (numberedVertexAction aB bB).stabilizer (opIdx1 aB bB full w op₀) ⊓
        (numberedVertexAction aB bB).stabilizer (opIdx2 aB bB full w op₀) := by
    rw [opStab2, compressGenerators, listGroup_compressWith groupMember_spec,
      Sift.stabilizerList_correct, h1, inf_comm]
  have h3 : listGroup (opStab3 aB bB full w l op₀) =
      (numberedVertexAction aB bB).stabilizer (opIdx1 aB bB full w op₀) ⊓
        (numberedVertexAction aB bB).stabilizer (opIdx2 aB bB full w op₀) ⊓
        (numberedVertexAction aB bB).stabilizer (opIdx3 aB bB full w op₀) := by
    rw [opStab3, compressGenerators, listGroup_compressWith groupMember_spec,
      Sift.stabilizerList_correct, h2, inf_comm]
  rw [opStabList, compressGenerators, listGroup_compressWith groupMember_spec,
    Sift.stabilizerList_correct, h3]
  ext g
  simp only [Subgroup.mem_inf, RightAction.mem_stabilizer, opStab, opIdx1, opIdx2, opIdx3, opIdx4]
  have hfix (v : Vertex P R) :
      (numberedVertexAction aB bB).act ((vertexNum aB bB).symm v) g = (vertexNum aB bB).symm v ↔
        (vertexAction P R).act v g = v := by
    rw [vertexNum_symm_act]
    exact (vertexNum aB bB).symm.injective.eq_iff
  rw [hfix, hfix, hfix, hfix]
  constructor
  · rintro ⟨⟨⟨h1', h2'⟩, h3'⟩, h4⟩
    exact optionPair_mk_eq full w _ _ _ _ (Prod.ext h1' h2') h3' h4
  · intro heq
    have hp1 : (vertexAction P R).act op₀.1.1 g = op₀.1.1 := congrArg (fun q => q.1.1) heq
    have hp2 : (vertexAction P R).act op₀.1.2 g = op₀.1.2 := congrArg (fun q => q.1.2) heq
    have ha : (vertexAction P R).act op₀.2.1.val g = op₀.2.1.val :=
      congrArg (fun q : Network.Guide.OptionPair (network full w) n => q.2.1.val) heq
    have hb : (vertexAction P R).act op₀.2.2.val g = op₀.2.2.val :=
      congrArg (fun q : Network.Guide.OptionPair (network full w) n => q.2.2.val) heq
    exact ⟨⟨⟨hp1, hp2⟩, ha⟩, hb⟩

theorem opStab_index_le :
    (opStab (network full w) n op₀).index ≤ (vertexCount aB bB) ^ 4 := by
  let H := opStab (network full w) n op₀
  let act := numberedVertexAction aB bB
  let f : G ⧸ H →
      (Fin (vertexCount aB bB) × Fin (vertexCount aB bB)) ×
        (Fin (vertexCount aB bB) × Fin (vertexCount aB bB)) :=
    Quotient.lift (fun g : G =>
      ((act.act (opIdx1 aB bB full w op₀) g⁻¹, act.act (opIdx2 aB bB full w op₀) g⁻¹),
       (act.act (opIdx3 aB bB full w op₀) g⁻¹, act.act (opIdx4 aB bB full w op₀) g⁻¹))) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply (s := H)).mp hrel
      have hfix (v : Vertex P R) (hv : (vertexAction P R).act v (g₁⁻¹ * g₂) = v) :
          act.act ((vertexNum aB bB).symm v) g₁⁻¹ = act.act ((vertexNum aB bB).symm v) g₂⁻¹ := by
        have h1 : act.act ((vertexNum aB bB).symm v) (g₁⁻¹ * g₂) = (vertexNum aB bB).symm v := by
          rw [vertexNum_symm_act, hv]
        have he := congrArg (fun z => act.act z g₂⁻¹) h1
        simpa only [← act.act_mul, mul_assoc, mul_inv_cancel, mul_one] using he
      have ha : (vertexAction P R).act op₀.2.1.val (g₁⁻¹ * g₂) = op₀.2.1.val :=
        congrArg (fun q : Network.Guide.OptionPair (network full w) n => q.2.1.val) hmem
      have hb : (vertexAction P R).act op₀.2.2.val (g₁⁻¹ * g₂) = op₀.2.2.val :=
        congrArg (fun q : Network.Guide.OptionPair (network full w) n => q.2.2.val) hmem
      exact Prod.ext
        (Prod.ext (hfix _ (congrArg (fun q => q.1.1) hmem))
          (hfix _ (congrArg (fun q => q.1.2) hmem)))
        (Prod.ext (hfix _ ha) (hfix _ hb)))
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep a
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep b
    apply Quotient.sound
    change (QuotientGroup.leftRel H) g₁ g₂
    rw [QuotientGroup.leftRel_apply]
    have hfix (v : Vertex P R)
        (hv : act.act ((vertexNum aB bB).symm v) g₁⁻¹ = act.act ((vertexNum aB bB).symm v) g₂⁻¹) :
        (vertexAction P R).act v (g₁⁻¹ * g₂) = v := by
      have h1 : act.act ((vertexNum aB bB).symm v) (g₁⁻¹ * g₂) = (vertexNum aB bB).symm v := by
        rw [act.act_mul, hv, ← act.act_mul, inv_mul_cancel, act.act_one]
      rw [vertexNum_symm_act] at h1
      exact (vertexNum aB bB).symm.injective h1
    have h1 := hfix op₀.1.1 (congrArg (fun q => q.1.1) hab)
    have h2 := hfix op₀.1.2 (congrArg (fun q => q.1.2) hab)
    have h3 := hfix op₀.2.1.val (congrArg (fun q => q.2.1) hab)
    have h4 := hfix op₀.2.2.val (congrArg (fun q => q.2.2) hab)
    exact optionPair_mk_eq full w _ _ _ _ (Prod.ext h1 h2) h3 h4
  rw [Subgroup.index_eq_card]
  have hle := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_prod, Nat.card_fin, pow_succ, pow_zero, one_mul, mul_assoc] using hle

variable [Finite G] (hl : listGroup l = ⊤)

/-- Explicit numbered cover of the orbit of `op₀` as right cosets of `opStab`. -/
def opDeck : Deck G :=
  Deck.build l hl (opStab (network full w) n op₀) (opStabList aB bB full w l op₀)
    (opStabList_eq aB bB full w l op₀ hl) ((vertexCount aB bB) ^ 4)
    (opStab_index_le aB bB full w op₀)

/-- Option pair corresponding to row `i` of `opDeck`. -/
def opAt (i : (opDeck aB bB full w l op₀ hl).Index) :
    Network.Guide.OptionPair (network full w) n :=
  (Network.Guide.optionAction (network full w) n).act op₀
    ((opDeck aB bB full w l op₀ hl).rep i)

theorem opAt_equivariant (i : (opDeck aB bB full w l op₀ hl).Index) (g : G) :
    (Network.Guide.optionAction (network full w) n).act (opAt aB bB full w l op₀ hl i) g =
      opAt aB bB full w l op₀ hl ((opDeck aB bB full w l op₀ hl).action.act i g) := by
  let D := opDeck aB bB full w l op₀ hl
  have hmem : D.rep i * g * (D.rep (D.action.act i g))⁻¹ ∈ opStab (network full w) n op₀ :=
    (D.move_iff i (D.action.act i g) g).mp rfl
  have hfix : (Network.Guide.optionAction (network full w) n).act op₀
      (D.rep i * g * (D.rep (D.action.act i g))⁻¹) = op₀ := hmem
  have he := congrArg (fun q => (Network.Guide.optionAction (network full w) n).act q
    (D.rep (D.action.act i g))) hfix
  simpa only [opAt, ← (Network.Guide.optionAction (network full w) n).act_mul,
    mul_assoc, inv_mul_cancel, mul_one] using he

theorem opAt_injective : Function.Injective (opAt aB bB full w l op₀ hl) := by
  intro i₁ i₂ heq
  let D := opDeck aB bB full w l op₀ hl
  have hmem : D.rep i₁ * (D.rep i₂)⁻¹ ∈ opStab (network full w) n op₀ := by
    change (Network.Guide.optionAction (network full w) n).act op₀ (D.rep i₁ * (D.rep i₂)⁻¹) = op₀
    rw [(Network.Guide.optionAction (network full w) n).act_mul]
    change (Network.Guide.optionAction (network full w) n).act
      (opAt aB bB full w l op₀ hl i₁) (D.rep i₂)⁻¹ = op₀
    rw [heq]
    change (Network.Guide.optionAction (network full w) n).act
      ((Network.Guide.optionAction (network full w) n).act op₀ (D.rep i₂)) (D.rep i₂)⁻¹ = op₀
    rw [← (Network.Guide.optionAction (network full w) n).act_mul, mul_inv_cancel,
      (Network.Guide.optionAction (network full w) n).act_one]
  have hcos : atCoset D.J (D.rep i₁) = atCoset D.J (D.rep i₂) :=
    (cosets_iff D.J (D.rep i₁) (D.rep i₂)).mpr hmem
  rw [D.rep_eq i₁, D.rep_eq i₂] at hcos
  exact D.roster.injective hcos

private theorem deck_exists_one {G : Type} [Group G] (D : Deck G) :
    ∃ i₀ : D.Index, D.rep i₀ ∈ D.J := by
  have h1 : atCoset D.J 1 ∈ D.roster.points := D.complete (atCoset D.J 1)
  obtain ⟨i₀, hi₀⟩ := List.get_of_mem h1
  refine ⟨i₀, ?_⟩
  have hcos : atCoset D.J (D.rep i₀) = atCoset D.J 1 := (D.rep_eq i₀).trans hi₀
  have h := (cosets_iff D.J (D.rep i₀) 1).mp hcos
  simpa only [inv_one, mul_one] using h

theorem opAt_first :
    ∃ i₀ : (opDeck aB bB full w l op₀ hl).Index, opAt aB bB full w l op₀ hl i₀ = op₀ :=
  deck_exists_one (opDeck aB bB full w l op₀ hl)

/-- Generators of `opStab` as elements of `opStab`. -/
def opStabGens : List (opStab (network full w) n op₀) :=
  Covering.inside (opStab (network full w) n op₀) (opStabList aB bB full w l op₀)
    (opStabList_eq aB bB full w l op₀ hl)

omit [Finite G] in
theorem opStabGens_top : listGroup (opStabGens aB bB full w l op₀ hl) = ⊤ :=
  Covering.inside_top _ _ _

omit [Finite G] in
theorem opStabGens_map :
    (opStabGens aB bB full w l op₀ hl).map (opStab (network full w) n op₀).subtype =
      opStabList aB bB full w l op₀ :=
  Covering.inside_map _ _ _

variable [DecidableEq G] (u : G →* Equiv.Perm (Fin s))

/-- Faithful right action of `opStab` on `Fin s` induced by `u`. -/
def opStabAction : RightAction (opStab (network full w) n op₀) (Fin s) where
  act a g := (u g.val)⁻¹ a
  act_one a := by simp
  act_mul a g h := by simp [mul_inv_rev]

omit [Finite G] [DecidableEq G] in
theorem opStabAction_faithful (faithful : Function.Injective u) :
    Function.Injective (opStabAction full w op₀ u).toPerm := by
  intro g h e
  have h1 : ∀ a : Fin s, u g.val a = u h.val a := fun a => by
    have ha := congrArg (fun q : Equiv.Perm (Fin s) => q a) e
    simpa [opStabAction, RightAction.toPerm, ← Equiv.Perm.inv_def] using ha
  exact Subtype.ext (faithful (Equiv.ext h1))

/-- Compressed generator list of `H'` inside `opStab`. -/
def opFirstGens : List (opStab (network full w) n op₀) :=
  NormalList.bracket (opStabAction full w op₀ u) (List.finRange s)
    (opStabGens aB bB full w l op₀ hl)
    (opStabGens aB bB full w l op₀ hl)
    (opStabGens aB bB full w l op₀ hl)

omit [Finite G] in
theorem opFirstGens_eq (faithful : Function.Injective u) :
    listGroup (opFirstGens aB bB full w l op₀ hl u) =
      opFirstDerived (network full w) n op₀ := by
  let _ : Finite G := Finite.of_injective u faithful
  have hnorm : (listGroup (opStabGens aB bB full w l op₀ hl)).Normal := by
    rw [opStabGens_top]; infer_instance
  rw [opFirstGens, NormalList.bracket_correct (opStabAction full w op₀ u) (List.finRange s)
    (opStabGens aB bB full w l op₀ hl) (opStabAction_faithful full w op₀ u faithful)
    List.mem_finRange (opStabGens_top aB bB full w l op₀ hl), opStabGens_top]
  rfl

/-- Compressed generator list of `H''` inside `opStab`. -/
def opSecondGensH : List (opStab (network full w) n op₀) :=
  NormalList.bracket (opStabAction full w op₀ u) (List.finRange s)
    (opStabGens aB bB full w l op₀ hl)
    (opFirstGens aB bB full w l op₀ hl u)
    (opFirstGens aB bB full w l op₀ hl u)

omit [Finite G] in
theorem opSecondGensH_eq (faithful : Function.Injective u) :
    listGroup (opSecondGensH aB bB full w l op₀ hl u) =
      opSecondDerived (network full w) n op₀ := by
  let _ : Finite G := Finite.of_injective u faithful
  have hnorm : (listGroup (opFirstGens aB bB full w l op₀ hl u)).Normal := by
    rw [opFirstGens_eq aB bB full w l op₀ hl u faithful]; infer_instance
  rw [opSecondGensH, NormalList.bracket_correct (opStabAction full w op₀ u) (List.finRange s)
    (opStabGens aB bB full w l op₀ hl) (opStabAction_faithful full w op₀ u faithful)
    List.mem_finRange (opStabGens_top aB bB full w l op₀ hl),
    opFirstGens_eq aB bB full w l op₀ hl u faithful, opSecondDerived,
    Subgroup.map_subtype_commutator]

/-- Generator list of `H''` embedded into `G`. -/
def opSecondGens : List G :=
  (opSecondGensH aB bB full w l op₀ hl u).map (opStab (network full w) n op₀).subtype

omit [Finite G] in
theorem opSecondGens_eq (faithful : Function.Injective u) :
    listGroup (opSecondGens aB bB full w l op₀ hl u) =
      (opSecondDerived (network full w) n op₀).map (opStab (network full w) n op₀).subtype := by
  rw [opSecondGens, listGroup_map, opSecondGensH_eq aB bB full w l op₀ hl u faithful]

omit [Finite G] [DecidableEq G] in
theorem opSecondDerived_index_fin (faithful : Function.Injective u) :
    (opSecondDerived (network full w) n op₀).index ≤ 2 ^ (4 * s) := by
  simpa only [Fintype.card_fin] using opSecondDerived_index op₀ u faithful

/-- Bounded transversal of `H''` in `H` of size at most `2 ^ (4 * s)`. -/
def opSecondReps (s : ℕ) : List (opStab (network full w) n op₀) :=
  open scoped Classical in
  Sift.stages (cosets (opSecondDerived (network full w) n op₀)) (QuotientGroup.mk 1)
    (opStabGens aB bB full w l op₀ hl) (2 ^ (4 * s))

omit [DecidableEq G] in
theorem opSecondReps_covers (faithful : Function.Injective u) :
    Covers (opSecondDerived (network full w) n op₀) (opSecondReps aB bB full w l op₀ hl s) := by
  classical
  intro g
  let L := opSecondDerived (network full w) n op₀
  have hmem : atCoset L g ∈ (opSecondReps aB bB full w l op₀ hl s).map (atCoset L) := by
    rw [List.mem_map]
    by_contra hmiss
    have hbd := (bounded_iff L (opStabGens aB bB full w l op₀ hl)
      (opStabGens_top aB bB full w l op₀ hl) (2 ^ (4 * s))).mpr
      (opSecondDerived_index_fin full w op₀ u faithful)
    rw [← Sift.reached_card] at hbd
    exact hbd.not_gt (Sift.strict_growth _ _ _ (g := g)
      ((opStabGens_top aB bB full w l op₀ hl).symm ▸ Subgroup.mem_top g) (2 ^ (4 * s))
      (mt (Sift.mem_reached _ _ _).mp hmiss))
  obtain ⟨r, hr, hcos⟩ := List.mem_map.mp hmem
  refine ⟨r, hr, ?_⟩
  have hrg : r * g⁻¹ ∈ L := (cosets_iff L r g).mp hcos
  have hgr : (r * g⁻¹)⁻¹ ∈ L := L.inv_mem hrg
  simpa only [mul_inv_rev, inv_inv] using hgr

/-- Conjugated `H''` generator list at row `i` of `opDeck`. -/
def opAtRowH2 (i : (opDeck aB bB full w l op₀ hl).Index) : List G :=
  (opSecondGens aB bB full w l op₀ hl u).map
    (MulAut.conj ((opDeck aB bB full w l op₀ hl).rep i)⁻¹).toMonoidHom

/-- Candidate transporter in cell `(i, j)` for transversal index `k`. -/
def opCellCand (s : ℕ) (i j : (opDeck aB bB full w l op₀ hl).Index)
    (k : Fin (opSecondReps aB bB full w l op₀ hl s).length) : G :=
  ((opDeck aB bB full w l op₀ hl).rep i)⁻¹ *
    ((opSecondReps aB bB full w l op₀ hl s).get k).val *
    (opDeck aB bB full w l op₀ hl).rep j

/-- Coset branch answer at `(i, j, k)`. -/
def scalarCellBranch (i j : (opDeck aB bB full w l op₀ hl).Index)
    (k : Fin (opSecondReps aB bB full w l op₀ hl s).length) : Option (GeneratorCoset G) :=
  Centers.constant (opAtRowH2 aB bB full w l op₀ hl u i)
    (scalarTable (bfsGuide aB bB full w)
      (opAt aB bB full w l op₀ hl i) (opAt aB bB full w l op₀ hl j))
    (opCellCand aB bB full w l op₀ hl s i j k)

/-- Merged and shortened answer for cell `(i, j)` of the scalar comparison table. -/
def scalarCell (i j : (opDeck aB bB full w l op₀ hl).Index) : Tables.Answer G :=
  shorten groupMember (GeneratorCoset.merge
    (List.ofFn (scalarCellBranch aB bB full w l op₀ hl u i j)))

private def conjOpStabEquiv (i : (opDeck aB bB full w l op₀ hl).Index) :
    opStab (network full w) n op₀ ≃*
      opStab (network full w) n (opAt aB bB full w l op₀ hl i) where
  toFun h :=
    ⟨((opDeck aB bB full w l op₀ hl).rep i)⁻¹ * h.val * (opDeck aB bB full w l op₀ hl).rep i, by
      change (Network.Guide.optionAction (network full w) n).act (opAt aB bB full w l op₀ hl i)
        (((opDeck aB bB full w l op₀ hl).rep i)⁻¹ * h.val *
          (opDeck aB bB full w l op₀ hl).rep i) = opAt aB bB full w l op₀ hl i
      simp only [opAt, ← (Network.Guide.optionAction (network full w) n).act_mul,
        ← mul_assoc, mul_inv_cancel, one_mul]
      rw [(Network.Guide.optionAction (network full w) n).act_mul,
        show (Network.Guide.optionAction (network full w) n).act op₀ h.val = op₀ from h.property]⟩
  invFun h :=
    ⟨(opDeck aB bB full w l op₀ hl).rep i * h.val * ((opDeck aB bB full w l op₀ hl).rep i)⁻¹, by
      change (Network.Guide.optionAction (network full w) n).act op₀
        ((opDeck aB bB full w l op₀ hl).rep i * h.val *
          ((opDeck aB bB full w l op₀ hl).rep i)⁻¹) = op₀
      rw [(Network.Guide.optionAction (network full w) n).act_mul,
        (Network.Guide.optionAction (network full w) n).act_mul]
      change (Network.Guide.optionAction (network full w) n).act
        ((Network.Guide.optionAction (network full w) n).act
          (opAt aB bB full w l op₀ hl i) h.val)
        ((opDeck aB bB full w l op₀ hl).rep i)⁻¹ = op₀
      rw [show (Network.Guide.optionAction (network full w) n).act
            (opAt aB bB full w l op₀ hl i) h.val = opAt aB bB full w l op₀ hl i from h.property,
        opAt, ← (Network.Guide.optionAction (network full w) n).act_mul, mul_inv_cancel,
        (Network.Guide.optionAction (network full w) n).act_one]⟩
  left_inv h := Subtype.ext (by simp [mul_assoc])
  right_inv h := Subtype.ext (by simp [mul_assoc])
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

omit [DecidableEq G] in
private theorem conjOpStabEquiv_secondDerived (i : (opDeck aB bB full w l op₀ hl).Index) :
    (opSecondDerived (network full w) n op₀).map
        (conjOpStabEquiv aB bB full w l op₀ hl i).toMonoidHom =
      opSecondDerived (network full w) n (opAt aB bB full w l op₀ hl i) := by
  let φ := conjOpStabEquiv aB bB full w l op₀ hl i
  have h1 : (opFirstDerived (network full w) n op₀).map φ.toMonoidHom =
      opFirstDerived (network full w) n (opAt aB bB full w l op₀ hl i) := by
    change Subgroup.map φ.toMonoidHom ⁅⊤, ⊤⁆ = ⁅⊤, ⊤⁆
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ φ.surjective]
  rw [opSecondDerived, opSecondDerived, Subgroup.map_subtype_commutator,
    Subgroup.map_subtype_commutator, Subgroup.map_commutator, h1]

theorem opAtRowH2_eq (faithful : Function.Injective u) (i : (opDeck aB bB full w l op₀ hl).Index) :
    listGroup (opAtRowH2 aB bB full w l op₀ hl u i) =
      (opSecondDerived (network full w) n (opAt aB bB full w l op₀ hl i)).map
        (opStab (network full w) n (opAt aB bB full w l op₀ hl i)).subtype := by
  rw [opAtRowH2, listGroup_map, opSecondGens_eq aB bB full w l op₀ hl u faithful,
    ← conjOpStabEquiv_secondDerived aB bB full w l op₀ hl i]
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    Subgroup.coe_subtype, conjOpStabEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h.val, ⟨h, hh, rfl⟩, rfl⟩

omit [Finite W] [Finite G] [DecidableEq G] in
private theorem corner_simple_vertex (v : Vertex P R) : IsSimpleRing (Corner v.2) := by
  rcases v with ⟨_ | _, e⟩
  · exact @cornerSimple _ _ ‹IsSemisimpleRing P.coeff› e
  · exact @cornerSimple _ _ ‹IsSemisimpleRing R.coeff› e

theorem scalarCell_exact (faithful : Function.Injective u)
    (c : (network full w).Coherent n) (hsame : AllUniform aB bB full w n)
    (i j : (opDeck aB bB full w l op₀ hl).Index) :
    answers (scalarCell aB bB full w l op₀ hl u i j) =
      scalarTable (bfsGuide aB bB full w)
        (opAt aB bB full w l op₀ hl i) (opAt aB bB full w l op₀ hl j) := by
  let _ : ∀ v : Vertex P R, IsSimpleRing (Corner v.2) := corner_simple_vertex
  let D := opDeck aB bB full w l op₀ hl
  let S := scalarTable (bfsGuide aB bB full w)
    (opAt aB bB full w l op₀ hl i) (opAt aB bB full w l op₀ hl j)
  let Li := listGroup (opAtRowH2 aB bB full w l op₀ hl u i)
  have hinv : ∀ b ∈ Li, ∀ g : G, b * g ∈ S ↔ g ∈ S := by
    intro b hb g
    rw [show Li = (opSecondDerived (network full w) n (opAt aB bB full w l op₀ hl i)).map
      (opStab (network full w) n (opAt aB bB full w l op₀ hl i)).subtype from
        opAtRowH2_eq aB bB full w l op₀ hl u faithful i] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    exact scalarTable_secondDerived_invariant c hsame
      (opAt aB bB full w l op₀ hl i) (opAt aB bB full w l op₀ hl j) hb' g
  have hbranch (k : Fin (opSecondReps aB bB full w l op₀ hl s).length) :
      answers (scalarCellBranch aB bB full w l op₀ hl u i j k) =
        S ∩ RightSet Li (opCellCand aB bB full w l op₀ hl s i j k) :=
    Centers.constant_exact (opAtRowH2 aB bB full w l op₀ hl u i) rfl S
      (opCellCand aB bB full w l op₀ hl s i j k) (fun b hb => hinv b hb _)
  have hunion : (⋃ z ∈ List.ofFn (scalarCellBranch aB bB full w l op₀ hl u i j),
      (GeneratorCoset.interpret z).solutions) = S := by
    ext g
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨z, hz, hg⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
      exact (hbranch k ▸ (show g ∈ answers (scalarCellBranch aB bB full w l op₀ hl u i j k) from hg)).1
    · intro hg
      have hact : D.action.act i g = j :=
        opAt_injective aB bB full w l op₀ hl ((opAt_equivariant aB bB full w l op₀ hl i g).symm.trans hg.1)
      have hh : D.rep i * g * (D.rep j)⁻¹ ∈ opStab (network full w) n op₀ :=
        (D.move_iff i j g).mp hact
      obtain ⟨r, hr, hdiff⟩ := opSecondReps_covers aB bB full w l op₀ hl u faithful ⟨_, hh⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨scalarCellBranch aB bB full w l op₀ hl u i j k,
        List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      change g ∈ answers (scalarCellBranch aB bB full w l op₀ hl u i j k)
      rw [hbranch k]
      refine ⟨hg, ?_⟩
      rw [mem_rightSet]
      have hmemL : ((D.rep i)⁻¹ * (⟨_, hh⟩ * ((opSecondReps aB bB full w l op₀ hl s).get k)⁻¹).val *
          D.rep i) ∈ Li := by
        rw [show Li = (opSecondDerived (network full w) n (opAt aB bB full w l op₀ hl i)).map
          (opStab (network full w) n (opAt aB bB full w l op₀ hl i)).subtype from
            opAtRowH2_eq aB bB full w l op₀ hl u faithful i]
        refine ⟨conjOpStabEquiv aB bB full w l op₀ hl i
          (⟨_, hh⟩ * ((opSecondReps aB bB full w l op₀ hl s).get k)⁻¹), ?_, rfl⟩
        rw [← conjOpStabEquiv_secondDerived aB bB full w l op₀ hl i]
        exact ⟨_, hdiff, rfl⟩
      have heq : g * (opCellCand aB bB full w l op₀ hl s i j k)⁻¹ =
          (D.rep i)⁻¹ * (⟨_, hh⟩ * ((opSecondReps aB bB full w l op₀ hl s).get k)⁻¹).val *
            D.rep i := by
        dsimp [opCellCand, D]
        simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      rwa [heq]
  have htern : TernaryClosed S :=
    fun _ _ _ a b c' => (scalarTable_compatible c hsame).ternary a b c'
  rw [scalarCell, shorten_exact groupMember groupMember_spec]
  exact (GeneratorCoset.merge_correct _ (hunion.symm ▸ htern)).trans hunion

theorem scalarCell_short (faithful : Function.Injective u)
    (i j : (opDeck aB bB full w l op₀ hl).Index) (b : GeneratorCoset G)
    (hb : scalarCell aB bB full w l op₀ hl u i j = some b) :
    b.generators.length ≤ (s + 1) ^ 2 := by
  unfold scalarCell shorten at hb
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hlen := compressWith_length u faithful groupMember_spec c.generators
  rw [Nat.card_fin, ← pow_two] at hlen
  exact hlen.trans (Nat.pow_le_pow_left (Nat.le_succ s) 2)

/-- Compatible `Tables.Input G` for the equal-maps scalar comparison table. -/
def scalarTableInput (faithful : Function.Injective u)
    (c : (network full w).Coherent n) (hsame : AllUniform aB bB full w n) :
    Tables.Input G where
  rows := (opDeck aB bB full w l op₀ hl).size
  action := (opDeck aB bB full w l op₀ hl).action
  cell := scalarCell aB bB full w l op₀ hl u
  compatible := by
    have heq : Tables.entries (scalarCell aB bB full w l op₀ hl u) =
        fun i j => scalarTable (bfsGuide aB bB full w)
          (opAt aB bB full w l op₀ hl i) (opAt aB bB full w l op₀ hl j) :=
      funext fun i => funext fun j => scalarCell_exact aB bB full w l op₀ hl u faithful c hsame i j
    rw [heq]
    have hcomp := scalarTable_compatible c hsame
    exact
      { moves := fun i j g hg =>
          opAt_injective aB bB full w l op₀ hl
            ((opAt_equivariant aB bB full w l op₀ hl i g).symm.trans (hcomp.moves hg))
        ternary := fun _ _ _ _ _ _ _ hg hh hk => hcomp.ternary hg hh hk }

theorem scalarTableInput_solutions (faithful : Function.Injective u)
    (c : (network full w).Coherent n) (hsame : AllUniform aB bB full w n) :
    (scalarTableInput aB bB full w l op₀ hl u faithful c hsame).solutions =
      Matches (opDeck aB bB full w l op₀ hl).action
        (fun i j => scalarTable (bfsGuide aB bB full w)
          (opAt aB bB full w l op₀ hl i) (opAt aB bB full w l op₀ hl j)) := by
  dsimp only [Tables.Input.solutions, scalarTableInput]
  congr 1
  funext i j
  exact scalarCell_exact aB bB full w l op₀ hl u faithful c hsame i j

theorem solutions_subset_scalarTableInput (faithful : Function.Injective u)
    (c : (network full w).Coherent n) (hsame : AllUniform aB bB full w n) :
    solutions P R x y ⊆
      (scalarTableInput aB bB full w l op₀ hl u faithful c hsame).solutions := by
  rw [scalarTableInput_solutions, ← solutions_target full w]
  intro g hg i
  have hmem := solutions_subset_scalarTable c hsame hg (opAt aB bB full w l op₀ hl i)
  rwa [opAt_equivariant aB bB full w l op₀ hl i g] at hmem

private theorem failsOptionPair_congr {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {N : Network F G I C} {D : N.Guide} {l : List G} {n : ℕ}
    {op₁ op₂ : Network.Guide.OptionPair N n} (e : op₁ = op₂)
    (h : FailsOptionPair N D l op₁) : FailsOptionPair N D l op₂ := e ▸ h

theorem scalarTableInput_ne_univ_of_fails (faithful : Function.Injective u)
    (c : (network full w).Coherent n) (hsame : AllUniform aB bB full w n)
    (hfail : FailsOptionPair (network full w) (bfsGuide aB bB full w) l op₀) :
    (scalarTableInput aB bB full w l op₀ hl u faithful c hsame).solutions ≠ Set.univ := by
  rw [scalarTableInput_solutions]
  obtain ⟨i₀, hi₀⟩ := opAt_first aB bB full w l op₀ hl
  exact scalarTable_ne_univ_of_fails (D := bfsGuide aB bB full w) hsame
    (opAt aB bB full w l op₀ hl) i₀ (failsOptionPair_congr hi₀.symm hfail)

end ConcreteScalarTable

end GI.Auxiliary.SingleExponential.Operators.Paths
