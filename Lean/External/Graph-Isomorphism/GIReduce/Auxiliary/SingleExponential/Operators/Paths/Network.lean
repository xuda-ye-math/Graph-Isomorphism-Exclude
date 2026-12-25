module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Vertices
public import GITheory.Auxiliary.SingleExponential.Operators.Paths.BFS
public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Scalar
public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Dimension
public import GIReduce.Auxiliary.SingleExponential.Operators.Labels
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Explicit vertex ordering, computable BFS guide, and discrepancy selectors

Order the vertices of the full-projection path network by concatenating the
canonical prime-splitter lists of primitive central idempotents on the right
and left sides. Using this explicit list gives a computable BFS guide, a
numbered vertex action, a canonical first failure stage, and deterministic
selectors for either a first failing option pair (in the equal-maps case) or
an orbit-oriented non-uniform endpoint pair (in the unequal-maps case).
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Ideals Aggregate Module
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Sift

section GenericPredicates

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]

/-- Predicate on a 4-tuple `(v, u, k₁, k₂)` stating that `k₁, k₂` are arrivals
from `v` to `u` at depth `n` whose identity-target or letter-source costs disagree. -/
def BadQuad (N : Network F G I C) (D : N.Guide) (l : List G) (n : ℕ) (v u k₁ k₂ : I) : Prop :=
  ∃ (h1 : N.Last n v u k₁) (h2 : N.Last n v u k₂),
    (D.arc (⟨k₁, h1⟩ : N.Arrival n v u)).cost true 1 ≠
      (D.arc (⟨k₂, h2⟩ : N.Arrival n v u)).cost true 1 ∨
    ∃ g ∈ letters l,
      (D.arc (⟨k₁, h1⟩ : N.Arrival n v u)).cost false g ≠
        (D.arc (⟨k₂, h2⟩ : N.Arrival n v u)).cost false g

end GenericPredicates

section OrderedNetwork

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
    {na nb : ℕ}
    (aB : Basis (Fin na) (ZMod p) P.coeff)
    (bB : Basis (Fin nb) (ZMod p) R.coeff)

/-- Embed a right-hand primitive central idempotent as a network vertex. -/
def mkRight (e : P.Center) : Vertex P R := ⟨Hand.right, e⟩

/-- Embed a left-hand primitive central idempotent as a network vertex. -/
def mkLeft (e : R.Center) : Vertex P R := ⟨Hand.left, e⟩

/-- Canonical ordered list of right-hand primitive central idempotents. -/
abbrev rightVertices : List P.Center := LabelOrder.values aB

/-- Canonical ordered list of left-hand primitive central idempotents. -/
abbrev leftVertices : List R.Center := LabelOrder.values bB

/-- Canonical ordered list of all vertices of the path network. -/
def vertexList : List (Vertex P R) :=
  (rightVertices aB).map mkRight ++ (leftVertices bB).map mkLeft

/-- Total number of vertices in the path network. -/
abbrev vertexCount : ℕ := (rightVertices aB).length + (leftVertices bB).length

theorem vertexList_length : (vertexList aB bB).length = vertexCount aB bB := by
  unfold vertexList vertexCount
  rw [List.length_append, List.length_map, List.length_map]

theorem mem_vertexList (v : Vertex P R) : v ∈ vertexList aB bB := by
  rw [vertexList, List.mem_append]
  rcases v with ⟨d, e⟩
  cases d
  · left
    exact List.mem_map.mpr ⟨e, (Center.prime aB).full e, rfl⟩
  · right
    exact List.mem_map.mpr ⟨e, (Center.prime bB).full e, rfl⟩

theorem vertexList_nodup : (vertexList aB bB).Nodup := by
  rw [vertexList, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (LabelOrder.nodup aB).map fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  · exact (LabelOrder.nodup bB).map fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  · intro u hu v hv heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact Hand.noConfusion (congrArg Sigma.fst heq)

/-- Canonical bijection between `Fin (vertexCount aB bB)` and `Vertex P R`. -/
def vertexNum : Fin (vertexCount aB bB) ≃ Vertex P R :=
  Equiv.ofBijective
    (fun i => (vertexList aB bB).get (i.cast (vertexList_length aB bB).symm))
    ⟨fun i j hij => by
        have hinj := List.nodup_iff_injective_get.mp (vertexList_nodup aB bB)
        exact Fin.ext (by simpa using congrArg Fin.val (hinj hij)),
      fun v => by
        obtain ⟨k, rfl⟩ := List.get_of_mem (mem_vertexList aB bB v)
        exact ⟨k.cast (vertexList_length aB bB), by simp⟩⟩

theorem vertexNum_apply (i : Fin (vertexCount aB bB)) :
    vertexNum aB bB i = (vertexList aB bB).get (i.cast (vertexList_length aB bB).symm) := rfl

theorem vertexNum_lt {i : Fin (vertexCount aB bB)} (hi : i.val < (rightVertices aB).length) :
    vertexNum aB bB i = ⟨Hand.right, (rightVertices aB).get ⟨i.val, hi⟩⟩ := by
  rw [vertexNum_apply]
  unfold vertexList
  rw [List.get_eq_getElem, List.getElem_append_left (by rw [List.length_map]; exact hi)]
  simp [mkRight]

theorem vertexNum_ge {i : Fin (vertexCount aB bB)} (hi : (rightVertices aB).length ≤ i.val) :
    vertexNum aB bB i =
      ⟨Hand.left, (leftVertices bB).get ⟨i.val - (rightVertices aB).length, by
        have hlt := i.isLt
        dsimp only [vertexCount] at hlt
        omega⟩⟩ := by
  rw [vertexNum_apply]
  unfold vertexList
  rw [List.get_eq_getElem, List.getElem_append_right (by rw [List.length_map]; exact hi)]
  simp [mkLeft]

theorem card_vertex_eq :
    let _ : Finite (Vertex P R) := finite_vertex P R
    @Fintype.card (Vertex P R) (Fintype.ofFinite _) = vertexCount aB bB := by
  let _ : Finite (Vertex P R) := finite_vertex P R
  let _ : Fintype (Vertex P R) := Fintype.ofFinite _
  exact (Fintype.card_congr (vertexNum aB bB).symm).trans (Fintype.card_fin _)

/-- Numbered right action of `G` on `Fin (vertexCount aB bB)` matching `vertexAction P R`. -/
def numberedVertexAction : RightAction G (Fin (vertexCount aB bB)) where
  act i g := (vertexNum aB bB).symm ((vertexAction P R).act (vertexNum aB bB i) g)
  act_one i := by simp [(vertexAction P R).act_one]
  act_mul i g h := by simp [(vertexAction P R).act_mul]

theorem vertexNum_act (i : Fin (vertexCount aB bB)) (g : G) :
    vertexNum aB bB ((numberedVertexAction aB bB).act i g) =
      (vertexAction P R).act (vertexNum aB bB i) g :=
  (vertexNum aB bB).apply_symm_apply _

theorem vertexNum_symm_act (v : Vertex P R) (g : G) :
    (numberedVertexAction aB bB).act ((vertexNum aB bB).symm v) g =
      (vertexNum aB bB).symm ((vertexAction P R).act v g) := by
  simp [numberedVertexAction]

theorem numberedVertexAction_side (i : Fin (vertexCount aB bB)) (g : G) :
    (vertexNum aB bB ((numberedVertexAction aB bB).act i g)).1 = (vertexNum aB bB i).1 := by
  rw [vertexNum_act]
  rcases vertexNum aB bB i with ⟨_ | _, _⟩ <;> rfl

/-- Number of elements in the `G`-orbit of vertex `i`, computed by `Sift.orbitReps`. -/
def vertexOrbitSize (l : List G) (i : Fin (vertexCount aB bB)) : ℕ :=
  (Sift.orbitReps (numberedVertexAction aB bB) i l).length

theorem vertexOrbitSize_eq (full : Full P R x) (w : Witnesses P R x y)
    {l : List G} (hl : listGroup l = ⊤) (i : Fin (vertexCount aB bB)) :
    vertexOrbitSize aB bB l i =
      Nat.card ((network full w).vertexOrbit (vertexNum aB bB i)) := by
  let N := network full w
  let _ : Finite (Vertex P R) := finite_vertex P R
  let _ : Fintype (Vertex P R) := Fintype.ofFinite _
  let reps := Sift.orbitReps (numberedVertexAction aB bB) i l
  let pts := reps.map ((numberedVertexAction aB bB).act i)
  have hnodup : pts.Nodup := Sift.stages_nodup (numberedVertexAction aB bB) i l _
  have hmem : ∀ j, j ∈ pts ↔ ∃ g : G, (numberedVertexAction aB bB).act i g = j := by
    intro j
    constructor
    · intro hj
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj
      exact ⟨r, rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨r, hr, hact⟩ :=
        Sift.orbitReps_complete (numberedVertexAction aB bB) i l (hl.symm ▸ Subgroup.mem_top g)
      exact List.mem_map.mpr ⟨r, hr, hact⟩
  let f : Fin pts.length → N.vertexOrbit (vertexNum aB bB i) := fun k =>
    ⟨vertexNum aB bB (pts.get k), by
      obtain ⟨g, hg⟩ := (hmem (pts.get k)).mp (List.get_mem _ _)
      refine ⟨g, ?_⟩
      change (vertexAction P R).act (vertexNum aB bB i) g = vertexNum aB bB (pts.get k)
      rw [← vertexNum_act, hg]⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ h
      have hv := (vertexNum aB bB).injective (congrArg Subtype.val h)
      exact List.nodup_iff_injective_get.mp hnodup hv
    · rintro ⟨v, ⟨g, rfl⟩⟩
      let j := (numberedVertexAction aB bB).act i g
      have hj : j ∈ pts := (hmem j).mpr ⟨g, rfl⟩
      obtain ⟨k, hk⟩ := List.get_of_mem hj
      refine ⟨k, Subtype.ext ?_⟩
      change vertexNum aB bB (pts.get k) = (vertexAction P R).act (vertexNum aB bB i) g
      rw [hk, vertexNum_act]
  rw [vertexOrbitSize]
  have hlen : reps.length = pts.length := (List.length_map _).symm
  rw [hlen, ← Fintype.card_fin pts.length, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective f hbij)

variable (full : Full P R x) (w : Witnesses P R x y)

/-- Computable BFS guide on the path network using the canonical vertex ordering. -/
def bfsGuide : (network full w).Guide :=
  open scoped Classical in
  (network full w).bfs (vs := vertexList aB bB) (mem_vertexList aB bB)

theorem bfsGuide_discrepancy {l : List G} (hl : listGroup l = ⊤)
    (hbad : solutions P R x y ≠ Set.univ) :
    ∃ n, n < vertexCount aB bB ∧ ¬ (bfsGuide aB bB full w).Test l n := by
  let _ : Finite (Vertex P R) := finite_vertex P R
  let _ : Fintype (Vertex P R) := Fintype.ofFinite _
  have hbadN : (network full w).solutions true ≠ Set.univ := by
    rwa [solutions_target full w]
  obtain ⟨n, hn, hfail⟩ := (bfsGuide aB bB full w).discrepancy l hl hbadN
  exact ⟨n, by rwa [card_vertex_eq aB bB] at hn, hfail⟩

/-- Canonical first failing stage (as an index in `Fin (vertexCount aB bB)`). -/
def failStage {l : List G} (hl : listGroup l = ⊤)
    (hbad : solutions P R x y ≠ Set.univ) : Fin (vertexCount aB bB) :=
  open scoped Classical in
  ⟨Nat.find (bfsGuide_discrepancy aB bB full w hl hbad),
    (Nat.find_spec (bfsGuide_discrepancy aB bB full w hl hbad)).1⟩

theorem failStage_failed {l : List G} (hl : listGroup l = ⊤)
    (hbad : solutions P R x y ≠ Set.univ) :
    ¬ (bfsGuide aB bB full w).Test l (failStage aB bB full w hl hbad).val := by
  classical
  exact (Nat.find_spec (bfsGuide_discrepancy aB bB full w hl hbad)).2

theorem failStage_before {l : List G} (hl : listGroup l = ⊤)
    (hbad : solutions P R x y ≠ Set.univ) (k : ℕ)
    (hk : k < (failStage aB bB full w hl hbad).val) :
    (bfsGuide aB bB full w).Test l k := by
  classical
  exact by_contra fun e => Nat.find_min (bfsGuide_discrepancy aB bB full w hl hbad) hk
    ⟨hk.trans (failStage aB bB full w hl hbad).isLt, e⟩

theorem failStage_coherent {l : List G} (hl : listGroup l = ⊤)
    (hbad : solutions P R x y ≠ Set.univ) :
    (network full w).Coherent (failStage aB bB full w hl hbad).val :=
  (bfsGuide aB bB full w).coherent_of_before hl (failStage_before aB bB full w hl hbad)

/-- All endpoint pairs have uniform algebra maps at stage `n`. -/
def AllUniform (n : ℕ) : Prop :=
  ∀ i j : Vertex P R, (bfsGuide aB bB full w).Uniform n i j

theorem allUniform_iff (n : ℕ) :
    AllUniform aB bB full w n ↔
      ∀ r : Fin (vertexCount aB bB * vertexCount aB bB),
        (bfsGuide aB bB full w).Uniform n
          (vertexNum aB bB r.divNat) (vertexNum aB bB r.modNat) := by
  constructor
  · intro h r
    exact h _ _
  · intro h u v
    let i := (vertexNum aB bB).symm u
    let j := (vertexNum aB bB).symm v
    let r : Fin (vertexCount aB bB * vertexCount aB bB) := finProdFinEquiv (i, j)
    have h1 : r.divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))
    have h2 : r.modNat = j := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))
    simpa [h1, h2, i, j] using h r

section NonuniformSelection

/-- Predicate on pair slots `r : Fin (V * V)` for non-uniform maps at stage `n`. -/
def NonuniformSlot (n : ℕ) (r : Fin (vertexCount aB bB * vertexCount aB bB)) : Prop :=
  ¬ (bfsGuide aB bB full w).Uniform n
      (vertexNum aB bB r.divNat) (vertexNum aB bB r.modNat)

theorem exists_nonuniformSlot {n : ℕ} (hnu : ¬ AllUniform aB bB full w n) :
    ∃ r : Fin (vertexCount aB bB * vertexCount aB bB), NonuniformSlot aB bB full w n r := by
  by_contra! hall
  exact hnu ((allUniform_iff aB bB full w n).mpr fun r => Classical.not_not.mp (hall r))

open scoped Classical in
/-- First non-uniform slot in the canonical product order `Fin (V * V)`. -/
def firstNonuniformSlot {n : ℕ} (hnu : ¬ AllUniform aB bB full w n) :
    Fin (vertexCount aB bB * vertexCount aB bB) :=
  (Finset.univ.filter (NonuniformSlot aB bB full w n)).min' (by
    obtain ⟨r, hr⟩ := exists_nonuniformSlot aB bB full w hnu
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩)

theorem firstNonuniformSlot_spec {n : ℕ} (hnu : ¬ AllUniform aB bB full w n) :
    NonuniformSlot aB bB full w n (firstNonuniformSlot aB bB full w hnu) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem firstNonuniformSlot_min {n : ℕ} (hnu : ¬ AllUniform aB bB full w n)
    (r : Fin (vertexCount aB bB * vertexCount aB bB))
    (hr : r.val < (firstNonuniformSlot aB bB full w hnu).val) :
    ¬ NonuniformSlot aB bB full w n r := by
  classical
  intro hbad
  have hle := Finset.min'_le (Finset.univ.filter (NonuniformSlot aB bB full w n)) r
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
  exact (not_le_of_gt (show r < firstNonuniformSlot aB bB full w hnu from hr)) hle

/-- Oriented non-uniform endpoint pair `(i, j)` with `|orbit(i)| ≤ |orbit(j)|`. -/
def orientedPair {n : ℕ} (hnu : ¬ AllUniform aB bB full w n) (l : List G) :
    Fin (vertexCount aB bB) × Fin (vertexCount aB bB) :=
  let r := firstNonuniformSlot aB bB full w hnu
  if vertexOrbitSize aB bB l r.divNat ≤ vertexOrbitSize aB bB l r.modNat then
    (r.divNat, r.modNat)
  else
    (r.modNat, r.divNat)

theorem orientedPair_nonuniform {n : ℕ} (hnu : ¬ AllUniform aB bB full w n)
    (c : (network full w).Coherent n) (l : List G) :
    ¬ (bfsGuide aB bB full w).Uniform n
        (vertexNum aB bB (orientedPair aB bB full w hnu l).1)
        (vertexNum aB bB (orientedPair aB bB full w hnu l).2) := by
  dsimp only [orientedPair]
  split_ifs with h
  · exact firstNonuniformSlot_spec aB bB full w hnu
  · exact (bfsGuide aB bB full w).reversed c (firstNonuniformSlot_spec aB bB full w hnu)

theorem orientedPair_orbit_le {n : ℕ} (hnu : ¬ AllUniform aB bB full w n)
    {l : List G} (hl : listGroup l = ⊤) :
    Nat.card ((network full w).vertexOrbit
        (vertexNum aB bB (orientedPair aB bB full w hnu l).1)) ≤
      Nat.card ((network full w).vertexOrbit
        (vertexNum aB bB (orientedPair aB bB full w hnu l).2)) := by
  rw [← vertexOrbitSize_eq aB bB full w hl, ← vertexOrbitSize_eq aB bB full w hl]
  dsimp only [orientedPair]
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

end NonuniformSelection

section UniformSelection

variable {n : ℕ} (l : List G)

/-- A 4-tuple index `(i, j, k₁, k₂)` encoded as `Fin ((V * V) * (V * V))`. -/
abbrev QuadSlot := Fin ((vertexCount aB bB * vertexCount aB bB) *
  (vertexCount aB bB * vertexCount aB bB))

def quadI (r : QuadSlot aB bB) : Fin (vertexCount aB bB) := r.divNat.divNat
def quadJ (r : QuadSlot aB bB) : Fin (vertexCount aB bB) := r.divNat.modNat
def quadK1 (r : QuadSlot aB bB) : Fin (vertexCount aB bB) := r.modNat.divNat
def quadK2 (r : QuadSlot aB bB) : Fin (vertexCount aB bB) := r.modNat.modNat

/-- Predicate on 4-tuple slots: `k₁, k₂` are arrivals from `i` to `j` with discrepant costs. -/
def BadQuadSlot (n : ℕ) (r : QuadSlot aB bB) : Prop :=
  BadQuad (network full w) (bfsGuide aB bB full w) l n
    (vertexNum aB bB (quadI aB bB r)) (vertexNum aB bB (quadJ aB bB r))
    (vertexNum aB bB (quadK1 aB bB r)) (vertexNum aB bB (quadK2 aB bB r))

theorem exists_badQuadSlot (hsame : AllUniform aB bB full w n)
    (hfail : ¬ (bfsGuide aB bB full w).Test l n) :
    ∃ r : QuadSlot aB bB, BadQuadSlot aB bB full w l n r := by
  let N := network full w
  let D := bfsGuide aB bB full w
  have hnot : ¬ (D.Equal n true 1 ∧ ∀ g ∈ letters l, D.Equal n false g) :=
    fun h => hfail ⟨hsame, h⟩
  have hpair : ∃ (v u : Vertex P R) (a b : N.Arrival n v u),
      (D.arc a).cost true 1 ≠ (D.arc b).cost true 1 ∨
      ∃ g ∈ letters l, (D.arc a).cost false g ≠ (D.arc b).cost false g := by
    by_contra! hall
    apply hnot
    refine ⟨fun v u a b => (hall v u a b).1, fun g hg v u a b => (hall v u a b).2 g hg⟩
  obtain ⟨v, u, a, b, hdiff⟩ := hpair
  let p1 : Fin (vertexCount aB bB * vertexCount aB bB) :=
    finProdFinEquiv ((vertexNum aB bB).symm v, (vertexNum aB bB).symm u)
  let p2 : Fin (vertexCount aB bB * vertexCount aB bB) :=
    finProdFinEquiv ((vertexNum aB bB).symm a.val, (vertexNum aB bB).symm b.val)
  let r : QuadSlot aB bB := finProdFinEquiv (p1, p2)
  have hr1 : r.divNat = p1 := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (p1, p2))
  have hr2 : r.modNat = p2 := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (p1, p2))
  have hi : quadI aB bB r = (vertexNum aB bB).symm v := by
    rw [quadI, hr1]; exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
  have hj : quadJ aB bB r = (vertexNum aB bB).symm u := by
    rw [quadJ, hr1]; exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
  have hk1 : quadK1 aB bB r = (vertexNum aB bB).symm a.val := by
    rw [quadK1, hr2]; exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
  have hk2 : quadK2 aB bB r = (vertexNum aB bB).symm b.val := by
    rw [quadK2, hr2]; exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
  refine ⟨r, ?_⟩
  dsimp only [BadQuadSlot]
  rw [hi, hj, hk1, hk2, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨a.property, b.property, hdiff⟩

open scoped Classical in
/-- Canonical first failing 4-tuple slot when all maps are uniform at stage `n`. -/
def firstBadQuadSlot (hsame : AllUniform aB bB full w n)
    (hfail : ¬ (bfsGuide aB bB full w).Test l n) : QuadSlot aB bB :=
  (Finset.univ.filter (BadQuadSlot aB bB full w l n)).min' (by
    obtain ⟨r, hr⟩ := exists_badQuadSlot aB bB full w l hsame hfail
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩)

theorem firstBadQuadSlot_spec (hsame : AllUniform aB bB full w n)
    (hfail : ¬ (bfsGuide aB bB full w).Test l n) :
    BadQuadSlot aB bB full w l n (firstBadQuadSlot aB bB full w l hsame hfail) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem firstBadQuadSlot_min (hsame : AllUniform aB bB full w n)
    (hfail : ¬ (bfsGuide aB bB full w).Test l n) (r : QuadSlot aB bB)
    (hr : r.val < (firstBadQuadSlot aB bB full w l hsame hfail).val) :
    ¬ BadQuadSlot aB bB full w l n r := by
  classical
  intro hbad
  have hle := Finset.min'_le (Finset.univ.filter (BadQuadSlot aB bB full w l n)) r
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
  exact (not_le_of_gt (show r < firstBadQuadSlot aB bB full w l hsame hfail from hr)) hle

/-- Generic extraction of an `OptionPair` from `BadQuad`. -/
def BadQuad.toOptionPair {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {N : Network F G I C} {D : N.Guide} {l : List G} {n : ℕ} {v u k₁ k₂ : I}
    (h : BadQuad N D l n v u k₁ k₂) : Network.Guide.OptionPair N n :=
  ⟨(v, u), ⟨k₁, h.choose⟩, ⟨k₂, h.choose_spec.choose⟩⟩

/-- Predicate on an `OptionPair` stating that its identity-target or letter-source costs disagree. -/
def FailsOptionPair {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C) (D : N.Guide) (l : List G) {n : ℕ}
    (op : Network.Guide.OptionPair N n) : Prop :=
  (D.arc op.2.1).cost true 1 ≠ (D.arc op.2.2).cost true 1 ∨
  ∃ g ∈ letters l,
    (D.arc op.2.1).cost false g ≠ (D.arc op.2.2).cost false g

theorem BadQuad.fails {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {N : Network F G I C} {D : N.Guide} {l : List G} {n : ℕ} {v u k₁ k₂ : I}
    (h : BadQuad N D l n v u k₁ k₂) :
    FailsOptionPair N D l h.toOptionPair :=
  h.choose_spec.choose_spec

/-- Canonical failing `OptionPair` extracted from `firstBadQuadSlot`. -/
def firstBadOptionPair (hsame : AllUniform aB bB full w n)
    (hfail : ¬ (bfsGuide aB bB full w).Test l n) :
    Network.Guide.OptionPair (network full w) n :=
  (firstBadQuadSlot_spec aB bB full w l hsame hfail).toOptionPair

theorem firstBadOptionPair_fails (hsame : AllUniform aB bB full w n)
    (hfail : ¬ (bfsGuide aB bB full w).Test l n) :
    FailsOptionPair (network full w) (bfsGuide aB bB full w) l
      (firstBadOptionPair aB bB full w l hsame hfail) :=
  (firstBadQuadSlot_spec aB bB full w l hsame hfail).fails

end UniformSelection

end OrderedNetwork

end GI.Auxiliary.SingleExponential.Operators.Paths
