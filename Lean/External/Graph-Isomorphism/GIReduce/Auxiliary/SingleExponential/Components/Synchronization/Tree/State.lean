module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Root
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Hierarchy
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Tree

@[expose] public section

/-!
# Concrete covering-tree states, generator compression, and level bounds

Each tree level is stored as a `NodeState` carrying `done : Bool`, nested
subgroups `K = leafStab A ⊓ H` with `H ≤ centerStab A`, compressed generator
lists `p, k` of length at most `s * s`, and the global integer invariant
`(H.index * K.relIndex H)^7 * K.relIndex H ≤ A.n^8`.

Subdividing a level with threshold `R ≥ 2^(8*s)` uses `Covering.globalGroup`
and `Covering.globalList` for `H'`, and `Covering.sections` at the crossing
prefix for `K' = K ⊓ H' = K ⊓ stable u t*`, compressing both generator lists
so bit-lengths remain uniformly bounded across all levels.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches GI.Sift Ideals Aggregate

section SectionsLemma

variable {G : Type} [Group G] {s : ℕ} (u : G →* Equiv.Perm (Fin s))
    (hi : Function.Injective u)

theorem K_inf_globalGroup_eq_stable (H K : Subgroup G) (hKH : K ≤ H)
    {R : ℕ} (hr : R ≤ K.relIndex H) :
    K ⊓ globalGroup u hi K H hr =
      (stable (u.comp K.subtype)
        (crossing (u.comp H.subtype) (K.subgroupOf H) (hi.comp H.subtype_injective) hr)).map
        K.subtype := by
  let t := crossing (u.comp H.subtype) (K.subgroupOf H) (hi.comp H.subtype_injective) hr
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.coe_subtype]
  constructor
  · rintro ⟨hgK, hgH'⟩
    obtain ⟨x, hx, rfl⟩ := hgH'
    have hstab : x ∈ stable (u.comp H.subtype) t := gate_le _ _ _ hx
    refine ⟨⟨x.val, hgK⟩, ?_, rfl⟩
    intro a
    exact hstab a
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.property, ⟨x.val, hKH x.property⟩, ?_, rfl⟩
    have hy : (⟨x.val, hKH x.property⟩ : H) ∈ stable (u.comp H.subtype) t := fun a => hx a
    exact ⟨⟨x.val, hKH x.property⟩, ⟨x.property, hy⟩, fun _ _ => rfl⟩

end SectionsLemma

section NodeStateDef

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}

/-- One level of the concrete transitive covering tree over `A`. -/
structure NodeState (A : Demand P R x y d) (l : List G) (hl : listGroup l = ⊤)
    (u : G →* Equiv.Perm (Fin s)) where
  done : Bool
  H : Subgroup G
  K : Subgroup G
  hH_le : H ≤ centerStab A
  hK_eq : K = leafStab A ⊓ H
  p : List G
  k : List G
  hp : listGroup p = H
  hk : listGroup k = K
  p_len : p.length ≤ s * s
  k_len : k.length ≤ s * s
  inv : (H.index * K.relIndex H) ^ 7 * K.relIndex H ≤ A.n ^ 8

namespace NodeState

variable {A : Demand P R x y d} {l : List G} {hl : listGroup l = ⊤}
    {u : G →* Equiv.Perm (Fin s)} (S : NodeState A l hl u)

theorem K_le_H : S.K ≤ S.H := S.hK_eq ▸ inf_le_right

theorem K_le_leafStab : S.K ≤ leafStab A := S.hK_eq ▸ inf_le_left

theorem t_eq_leaf : S.K.relIndex S.H = (leafStab A).relIndex S.H := by
  change (S.K.subgroupOf S.H).index = ((leafStab A).subgroupOf S.H).index
  refine congrArg Subgroup.index ?_
  ext ⟨g, hg⟩
  simp only [Subgroup.mem_subgroupOf, S.hK_eq, Subgroup.mem_inf, hg, and_true]

theorem H_index_pow7 [Finite G] : S.H.index ^ 7 ≤ A.n ^ 8 :=
  nodes_pow7_le (by change 1 ≤ (S.K.subgroupOf S.H).index; exact Subgroup.index_pos) S.inv

private theorem pow7_le_sq {a n : ℕ} (hn : 0 < n) (h : a ^ 7 ≤ n ^ 8) : a ≤ n ^ 2 := by
  have h14 : n ^ 8 ≤ (n ^ 2) ^ 7 := by
    have : (n ^ 2) ^ 7 = n ^ 14 := by ring
    rw [this]
    exact Nat.pow_le_pow_right hn (by decide)
  have h7 : a ^ 7 ≤ (n ^ 2) ^ 7 := h.trans h14
  by_contra hgt
  have hlt : n ^ 2 < a := Nat.lt_of_not_ge hgt
  have := Nat.pow_lt_pow_left hlt (by decide : 7 ≠ 0)
  omega

theorem H_index_le_sq [Finite G] : S.H.index ≤ A.n ^ 2 :=
  pow7_le_sq A.pos S.H_index_pow7

theorem K_index_le_sq [Finite G] : S.K.index ≤ A.n ^ 2 := by
  have hmul : S.K.index = S.H.index * S.K.relIndex S.H := by
    rw [mul_comm, Subgroup.relIndex_mul_index S.K_le_H]
  have htpos : 1 ≤ S.K.relIndex S.H := by
    change 1 ≤ (S.K.subgroupOf S.H).index
    exact Subgroup.index_pos
  have hpow : S.K.index ^ 7 ≤ A.n ^ 8 := by
    rw [hmul]
    exact (Nat.le_mul_of_pos_right _ htpos).trans S.inv
  exact pow7_le_sq A.pos hpow

/-- Coset deck of the parent level `S.H` built with the uniform bound `A.n ^ 2`. -/
def deck [Finite G] : Deck G :=
  Deck.build l hl S.H S.p S.hp (A.n ^ 2) S.H_index_le_sq

theorem deck_unitBase [Finite G] : UnitBase S.deck :=
  build_unitBase l hl S.H S.p S.hp (A.n ^ 2) S.H_index_le_sq

theorem deck_size [Finite G] : S.deck.size = S.H.index :=
  Deck.index _

theorem deck_t_eq [Finite G] (j : S.deck.Index) :
    (S.deck.rows A.action A.first j).length = S.K.relIndex S.H := by
  rw [Deck.length, S.t_eq_leaf]
  rfl

/-- Coset deck of the leaf-occurrence level `S.K` built with the uniform bound `A.n ^ 2`. -/
def leafDeck [Finite G] : Deck G :=
  Deck.build l hl S.K S.k S.hk (A.n ^ 2) S.K_index_le_sq

theorem leafDeck_unitBase [Finite G] : UnitBase S.leafDeck :=
  build_unitBase l hl S.K S.k S.hk (A.n ^ 2) S.K_index_le_sq

theorem leafDeck_size [Finite G] : S.leafDeck.size = S.K.index :=
  Deck.index _

/-- Hierarchy bundle for passing `S` to `Covering` routines. -/
def hierarchy : Covering.Hierarchy G where
  K := S.K
  H := S.H
  sub := S.K_le_H
  k := S.k
  p := S.p
  l := l
  low := S.hk
  high := S.hp
  top := hl

/-- Initial root state `(false, centerStab A, leafStab A)`. -/
def root [Finite G] (A : Demand P R x y d) (l : List G) (hl : listGroup l = ⊤)
    (u : G →* Equiv.Perm (Fin s)) (hi : Function.Injective u) : NodeState A l hl u where
  done := false
  H := centerStab A
  K := leafStab A
  hH_le := le_rfl
  hK_eq := (inf_eq_left.mpr (leafStab_le_centerStab A)).symm
  p := rootCenterGens A l hl
  k := rootLeafGens A l
  hp := rootCenterGens_eq A l hl
  hk := rootLeafGens_eq A l hl
  p_len := by unfold rootCenterGens; simpa only [Nat.card_fin] using compressGenerators_length u hi _
  k_len := by unfold rootLeafGens; simpa only [Nat.card_fin] using compressGenerators_length u hi _
  inv := by
    rw [rootCenters_mul_incidence A]
    have hpos : 1 ≤ (centerStab A).index := Subgroup.index_pos
    have hle : (leafStab A).relIndex (centerStab A) ≤ A.n := by
      rw [← rootCenters_mul_incidence A]
      exact Nat.le_mul_of_pos_left _ hpos
    calc
      A.n ^ 7 * (leafStab A).relIndex (centerStab A) ≤ A.n ^ 7 * A.n :=
        Nat.mul_le_mul_left _ hle
      _ = A.n ^ 8 := by ring

/-- Crossing prefix length for subdividing `S` at threshold `R`. -/
def cutPrefix (hi : Function.Injective u) {R : ℕ} (hr : R ≤ S.K.relIndex S.H) : ℕ :=
  crossing (u.comp S.H.subtype) (S.K.subgroupOf S.H) (hi.comp S.H.subtype_injective) hr

/-- Compressed generator list of `H' = globalGroup u hi S.K S.H hr`. -/
def nextHList [Finite G] (hi : Function.Injective u) {R : ℕ} (hr : R ≤ S.K.relIndex S.H) :
    List G :=
  compressGenerators
    (globalList u hi S.K S.H S.hierarchy.lower (inside_top _ _ _)
      S.hierarchy.upper hr)

/-- Compressed generator list of `K' = S.K ⊓ H'` computed via `Covering.sections`. -/
def nextKList (hi : Function.Injective u) {R : ℕ} (hr : R ≤ S.K.relIndex S.H) : List G :=
  compressGenerators
    ((sections (u.comp S.K.subtype) (S.cutPrefix hi hr) (inside S.K S.k S.hk)).map S.K.subtype)

theorem nextHList_eq [Finite G] (hi : Function.Injective u) {R : ℕ} (hR : 1 ≤ R)
    (hr : R ≤ S.K.relIndex S.H) :
    listGroup (S.nextHList hi hr) = globalGroup u hi S.K S.H hr := by
  rw [nextHList, compressGenerators, listGroup_compressWith groupMember_spec,
    global_top u hi S.K S.H S.hierarchy.lower (inside_top _ _ _)
      S.hierarchy.upper (inside_top _ _ _) hR hr]

theorem nextKList_eq [Finite G] (hi : Function.Injective u) {R : ℕ} (hr : R ≤ S.K.relIndex S.H) :
    listGroup (S.nextKList hi hr) = S.K ⊓ globalGroup u hi S.K S.H hr := by
  rw [nextKList, compressGenerators, listGroup_compressWith groupMember_spec,
    listGroup_map, sections_top _ _ _ (inside_top _ _ _),
    K_inf_globalGroup_eq_stable u hi S.H S.K S.K_le_H hr]
  rfl

theorem subdivide_coverStep [Finite G] (hi : Function.Injective u) {R : ℕ}
    (hR : 2 ^ (8 * s) ≤ R) (hr : R ≤ S.K.relIndex S.H) :
    CoverStep s S.H.index (S.K.relIndex S.H)
      ((globalGroup u hi S.K S.H hr).relIndex S.H)
      (globalGroup u hi S.K S.H hr).index
      ((S.K ⊓ globalGroup u hi S.K S.H hr).relIndex (globalGroup u hi S.K S.H hr)) := by
  let H' := globalGroup u hi S.K S.H hr
  let J' := localGroup u hi S.K S.H hr
  have hrel : H'.relIndex S.H = J'.index := by
    change (H'.subgroupOf S.H).index = J'.index
    congr 1
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_subgroupOf, H', globalGroup, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨by rintro ⟨y, hy, hyx⟩; exact (show y = ⟨x, hx⟩ from Subtype.ext hyx) ▸ hy,
      fun hx' => ⟨⟨x, hx⟩, hx', rfl⟩⟩
  have hinf : (S.K ⊓ H').relIndex H' = S.K.relIndex H' := by
    change ((S.K ⊓ H').subgroupOf H').index = (S.K.subgroupOf H').index
    exact congrArg Subgroup.index (by ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf])
  refine ⟨?_, ?_, ?_⟩
  · rw [hrel]
    exact hR.trans (reaches _ _ _ _)
  · rw [hrel]
    exact Subgroup.index_map_subtype J'
  · rw [hrel, hinf]
    have hKJ : S.K.relIndex H' = (S.K.subgroupOf S.H).relIndex J' :=
      (Subgroup.relIndex_comap S.K S.H.subtype J').symm
    rw [hKJ, mul_comm]
    exact mass _ _ _ _

/-- One subdivision transition when `R < S.K.relIndex S.H`. -/
def subdivide [Finite G] (hi : Function.Injective u) (R : ℕ) (hR : 2 ^ (8 * s) ≤ R)
    (hlt : R < S.K.relIndex S.H) : NodeState A l hl u :=
  have hR1 : 1 ≤ R := (Nat.one_le_two_pow (n := 8 * s)).trans hR
  have hJH : globalGroup u hi S.K S.H hlt.le ≤ S.H := global_le u hi S.K S.H hlt.le
  { done := false
    H := globalGroup u hi S.K S.H hlt.le
    K := S.K ⊓ globalGroup u hi S.K S.H hlt.le
    hH_le := hJH.trans S.hH_le
    hK_eq := by
      ext g
      simp only [Subgroup.mem_inf]
      exact ⟨fun ⟨h1, h2⟩ => ⟨S.K_le_leafStab h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨S.hK_eq.symm ▸ ⟨h1, hJH h2⟩, h2⟩⟩
    p := S.nextHList hi hlt.le
    k := S.nextKList hi hlt.le
    hp := S.nextHList_eq hi hR1 hlt.le
    hk := S.nextKList_eq hi hlt.le
    p_len := by unfold nextHList; simpa only [Nat.card_fin] using compressGenerators_length u hi _
    k_len := by unfold nextKList; simpa only [Nat.card_fin] using compressGenerators_length u hi _
    inv := (tree_invariant_step (S.subdivide_coverStep hi hR hlt.le)).trans S.inv }

theorem subdivide_branch_bounds [Finite G] (hi : Function.Injective u) (R : ℕ)
    (hR : 2 ^ (8 * s) ≤ R) (hlt : R < S.K.relIndex S.H) :
    R ≤ (S.subdivide hi R hR hlt).H.relIndex S.H ∧
      (S.subdivide hi R hR hlt).H.relIndex S.H ≤ max 1 (s ^ 2) * R := by
  have hR1 : 1 ≤ R := (Nat.one_le_two_pow (n := 8 * s)).trans hR
  let J' := localGroup u hi S.K S.H hlt.le
  have hrel : (S.subdivide hi R hR hlt).H.relIndex S.H = J'.index := by
    change ((globalGroup u hi S.K S.H hlt.le).subgroupOf S.H).index = J'.index
    congr 1
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_subgroupOf, globalGroup, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨by rintro ⟨y, hy, hyx⟩; exact (show y = ⟨x, hx⟩ from Subtype.ext hyx) ▸ hy,
      fun hx' => ⟨⟨x, hx⟩, hx', rfl⟩⟩
  rw [hrel]
  exact ⟨reaches _ _ _ _, width _ _ _ _ hR1⟩

theorem subdivide_t_lt [Finite G] (hi : Function.Injective u) (hs : 1 ≤ s) (R : ℕ)
    (hR : 2 ^ (8 * s) ≤ R) (hlt : R < S.K.relIndex S.H) :
    (S.subdivide hi R hR hlt).K.relIndex (S.subdivide hi R hR hlt).H < S.K.relIndex S.H :=
  cover_step_lt hs (lt_of_le_of_lt (Nat.zero_le R) hlt) (S.subdivide_coverStep hi hR hlt.le)

/-- Single uniform transition step at threshold `R`: freeze if `done` or `t ≤ R`, else subdivide. -/
def step [Finite G] (hi : Function.Injective u) (R : ℕ) (hR : 2 ^ (8 * s) ≤ R) :
    NodeState A l hl u :=
  if S.done then S
  else if hle : S.K.relIndex S.H ≤ R then
    { S with done := true }
  else
    S.subdivide hi R hR (Nat.lt_of_not_ge hle)

theorem step_done_true [Finite G] (hi : Function.Injective u) (R : ℕ) (hR : 2 ^ (8 * s) ≤ R)
    (hd : S.done = true) : S.step hi R hR = S := by
  simp [step, hd]

theorem step_H_le [Finite G] (hi : Function.Injective u) (R : ℕ) (hR : 2 ^ (8 * s) ≤ R) :
    (S.step hi R hR).H ≤ S.H := by
  unfold step
  split_ifs with hd hle
  · exact le_rfl
  · exact le_rfl
  · exact global_le u hi S.K S.H (Nat.lt_of_not_ge hle).le

end NodeState

end NodeStateDef

section TreeSequence

variable {F G W : Type} [Field F] [Group G] [Finite G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    (A : Demand P R x y d) (l : List G) (hl : listGroup l = ⊤)
    (u : G →* Equiv.Perm (Fin s)) (hi : Function.Injective u)

/-- Root threshold: `2 ^ (C * s)` when `u < 2 ^ (C * s)`, else `2 ^ (8 * s)`. -/
def rootThreshold (s C : ℕ) : ℕ :=
  if (centerStab A).index < 2 ^ (C * s) then 2 ^ (C * s) else 2 ^ (8 * s)

omit [Finite G] in
theorem rootThreshold_ge (s C : ℕ) (hC : 8 ≤ C) : 2 ^ (8 * s) ≤ rootThreshold A s C := by
  unfold rootThreshold
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right s hC)
  · exact le_rfl

/-- Concrete sequence of `NodeState`s along the covering tree for parameter `C ≥ 8`. -/
def treeState (C : ℕ) (hC : 8 ≤ C) : ℕ → NodeState A l hl u
  | 0 => NodeState.root A l hl u hi
  | k + 1 =>
    (fun S : NodeState A l hl u => S.step hi (2 ^ (8 * s)) le_rfl)^[k]
      ((NodeState.root A l hl u hi).step hi (rootThreshold A s C) (rootThreshold_ge A s C hC))

theorem treeState_zero (C : ℕ) (hC : 8 ≤ C) :
    treeState A l hl u hi C hC 0 = NodeState.root A l hl u hi := rfl

theorem treeState_one (C : ℕ) (hC : 8 ≤ C) :
    treeState A l hl u hi C hC 1 =
      (treeState A l hl u hi C hC 0).step hi (rootThreshold A s C) (rootThreshold_ge A s C hC) := rfl

theorem treeState_succ_succ (C : ℕ) (hC : 8 ≤ C) (k : ℕ) :
    treeState A l hl u hi C hC (k + 2) =
      (treeState A l hl u hi C hC (k + 1)).step hi (2 ^ (8 * s)) le_rfl :=
  Function.iterate_succ_apply' _ k _

/-- Effective subdivision threshold at level `r`. -/
def levelThreshold (s C r : ℕ) : ℕ :=
  if r = 0 then rootThreshold A s C else 2 ^ (8 * s)

omit [Finite G] in
theorem levelThreshold_ge (s C : ℕ) (hC : 8 ≤ C) (r : ℕ) :
    2 ^ (8 * s) ≤ levelThreshold A s C r := by
  unfold levelThreshold
  split_ifs
  · exact rootThreshold_ge A s C hC
  · exact le_rfl

theorem treeState_succ (C : ℕ) (hC : 8 ≤ C) (r : ℕ) :
    treeState A l hl u hi C hC (r + 1) =
      (treeState A l hl u hi C hC r).step hi (levelThreshold A s C r)
        (levelThreshold_ge A s C hC r) := by
  cases r with
  | zero => exact treeState_one A l hl u hi C hC
  | succ k => exact treeState_succ_succ A l hl u hi C hC k

theorem treeState_done_mono (C : ℕ) (hC : 8 ≤ C) {r : ℕ}
    (hd : (treeState A l hl u hi C hC r).done = true) :
    ∀ r', r ≤ r' → treeState A l hl u hi C hC r' = treeState A l hl u hi C hC r := by
  intro r' hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, treeState_succ, ih, NodeState.step_done_true _ hi _ _ hd]

theorem treeState_H_le_succ (C : ℕ) (hC : 8 ≤ C) (r : ℕ) :
    (treeState A l hl u hi C hC (r + 1)).H ≤ (treeState A l hl u hi C hC r).H := by
  rw [treeState_succ]
  exact NodeState.step_H_le _ hi _ _

theorem treeState_H_antitone (C : ℕ) (hC : 8 ≤ C) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    (treeState A l hl u hi C hC r₂).H ≤ (treeState A l hl u hi C hC r₁).H := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact (treeState_H_le_succ A l hl u hi C hC _).trans ih

private theorem treeState_t_add_le (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) (r : ℕ)
    (hnd : (treeState A l hl u hi C hC r).done = false) :
    (treeState A l hl u hi C hC r).K.relIndex (treeState A l hl u hi C hC r).H + r ≤ A.n := by
  induction r with
  | zero =>
    rw [Nat.add_zero, treeState_zero]
    change (leafStab A).relIndex (centerStab A) ≤ A.n
    rw [← rootCenters_mul_incidence A]
    exact Nat.le_mul_of_pos_left _ Subgroup.index_pos
  | succ k ih =>
    have hnd_k : (treeState A l hl u hi C hC k).done = false := by
      cases h : (treeState A l hl u hi C hC k).done with
      | false => rfl
      | true =>
        have heq := treeState_done_mono A l hl u hi C hC h (k + 1) (Nat.le_succ k)
        rw [heq, h] at hnd
        exact absurd hnd (by decide)
    have hstep := treeState_succ A l hl u hi C hC k
    rw [hstep] at hnd
    unfold NodeState.step at hnd
    rw [hnd_k] at hnd
    have hnotle : ¬ (treeState A l hl u hi C hC k).K.relIndex (treeState A l hl u hi C hC k).H ≤
        levelThreshold A s C k := by
      intro hle
      simp [hle] at hnd
    have hlt := Nat.lt_of_not_ge hnotle
    have hsub : treeState A l hl u hi C hC (k + 1) =
        (treeState A l hl u hi C hC k).subdivide hi (levelThreshold A s C k)
          (levelThreshold_ge A s C hC k) hlt := by
      rw [hstep, NodeState.step, hnd_k]
      simp [hnotle]
    have htlt := (treeState A l hl u hi C hC k).subdivide_t_lt hi hs
      (levelThreshold A s C k) (levelThreshold_ge A s C hC k) hlt
    rw [← hsub] at htlt
    have hk := ih hnd_k
    omega

theorem treeState_done_at_n (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) :
    (treeState A l hl u hi C hC A.n).done = true := by
  cases h : (treeState A l hl u hi C hC A.n).done with
  | true => rfl
  | false =>
    have hle := treeState_t_add_le A l hl u hi C hC hs A.n h
    have hpos : 0 < (treeState A l hl u hi C hC A.n).K.relIndex
        (treeState A l hl u hi C hC A.n).H := by
      change 0 < ((treeState A l hl u hi C hC A.n).K.subgroupOf _).index
      exact Subgroup.index_pos
    omega

theorem exists_depth_nat (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) :
    ∃ r : ℕ, r < A.n ∧ (treeState A l hl u hi C hC (r + 1)).done = true := by
  refine ⟨A.n - 1, Nat.sub_lt A.pos Nat.zero_lt_one, ?_⟩
  rw [Nat.sub_add_cancel A.pos]
  exact treeState_done_at_n A l hl u hi C hC hs

/-- Bottom level index `treeDepth < A.n`: the first `r` where `(treeState (r + 1)).done = true`. -/
def treeDepth (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) : Fin A.n :=
  open Classical in
  ⟨Nat.find (exists_depth_nat A l hl u hi C hC hs),
    (Nat.find_spec (exists_depth_nat A l hl u hi C hC hs)).1⟩

theorem treeDepth_done (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) :
    (treeState A l hl u hi C hC ((treeDepth A l hl u hi C hC hs).val + 1)).done = true := by
  classical
  exact (Nat.find_spec (exists_depth_nat A l hl u hi C hC hs)).2

theorem treeDepth_before (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) (j : ℕ)
    (hj : j < (treeDepth A l hl u hi C hC hs).val) :
    (treeState A l hl u hi C hC (j + 1)).done = false := by
  classical
  have hlt : j < A.n := hj.trans (treeDepth A l hl u hi C hC hs).isLt
  cases h : (treeState A l hl u hi C hC (j + 1)).done with
  | false => rfl
  | true => exact absurd ⟨hlt, h⟩ (Nat.find_min (exists_depth_nat A l hl u hi C hC hs) hj)

theorem treeDepth_not_done (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) (r : ℕ)
    (hr : r ≤ (treeDepth A l hl u hi C hC hs).val) :
    (treeState A l hl u hi C hC r).done = false := by
  cases r with
  | zero => rfl
  | succ j => exact treeDepth_before A l hl u hi C hC hs j (Nat.lt_of_succ_le hr)

theorem treeState_subdivide_lt (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) {r : ℕ}
    (hr : r < (treeDepth A l hl u hi C hC hs).val) :
    ∃ hlt : levelThreshold A s C r <
        (treeState A l hl u hi C hC r).K.relIndex (treeState A l hl u hi C hC r).H,
      treeState A l hl u hi C hC (r + 1) =
        (treeState A l hl u hi C hC r).subdivide hi (levelThreshold A s C r)
          (levelThreshold_ge A s C hC r) hlt := by
  have hnd := treeDepth_not_done A l hl u hi C hC hs r hr.le
  have hnd1 := treeDepth_before A l hl u hi C hC hs r hr
  have hstep := treeState_succ A l hl u hi C hC r
  rw [hstep, NodeState.step, hnd] at hnd1 ⊢
  have hnotle : ¬ (treeState A l hl u hi C hC r).K.relIndex (treeState A l hl u hi C hC r).H ≤
      levelThreshold A s C r := by
    intro hle
    simp [hle] at hnd1
  refine ⟨Nat.lt_of_not_ge hnotle, ?_⟩
  simp [hnotle]

theorem treeDepth_t_le (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) :
    (treeState A l hl u hi C hC (treeDepth A l hl u hi C hC hs).val).K.relIndex
      (treeState A l hl u hi C hC (treeDepth A l hl u hi C hC hs).val).H ≤
      levelThreshold A s C (treeDepth A l hl u hi C hC hs).val := by
  have hnd := treeDepth_not_done A l hl u hi C hC hs _ le_rfl
  have hd := treeDepth_done A l hl u hi C hC hs
  rw [treeState_succ, NodeState.step, hnd] at hd
  by_contra hnotle
  simp [hnotle, NodeState.subdivide] at hd

theorem treeState_branch_bounds (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) {r : ℕ}
    (hr : r < (treeDepth A l hl u hi C hC hs).val) :
    levelThreshold A s C r ≤
      (treeState A l hl u hi C hC (r + 1)).H.relIndex (treeState A l hl u hi C hC r).H ∧
    (treeState A l hl u hi C hC (r + 1)).H.relIndex (treeState A l hl u hi C hC r).H ≤
      max 1 (s ^ 2) * levelThreshold A s C r := by
  obtain ⟨hlt, heq⟩ := treeState_subdivide_lt A l hl u hi C hC hs hr
  rw [heq]
  exact NodeState.subdivide_branch_bounds _ hi _ _ hlt

/-- Smallest large level index: `1` when the root has fewer than `2 ^ (C * s)` centers, else `0`. -/
def minLarge (s C : ℕ) : ℕ :=
  if (centerStab A).index < 2 ^ (C * s) then 1 else 0

private theorem index_le_of_le {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) : H₂.index ≤ H₁.index := by
  rw [← Subgroup.relIndex_mul_index h]
  exact Nat.le_mul_of_pos_left _ (by change 0 < (H₁.subgroupOf H₂).index; exact Subgroup.index_pos)

theorem treeState_large_index (C : ℕ) (hC : 8 ≤ C) (hs : 1 ≤ s) {r : ℕ}
    (hmin : minLarge A s C ≤ r) (hr : r ≤ (treeDepth A l hl u hi C hC hs).val) :
    2 ^ (C * s) ≤ (treeState A l hl u hi C hC r).H.index := by
  unfold minLarge at hmin
  split_ifs at hmin with hsmall
  · have hpos : 0 < (treeDepth A l hl u hi C hC hs).val := lt_of_lt_of_le Nat.zero_lt_one (hmin.trans hr)
    have hbr := (treeState_branch_bounds A l hl u hi C hC hs hpos).1
    have hR0 : levelThreshold A s C 0 = 2 ^ (C * s) := by
      simp [levelThreshold, rootThreshold, hsmall]
    rw [hR0] at hbr
    have h1 : 2 ^ (C * s) ≤ (treeState A l hl u hi C hC 1).H.index := by
      have hmul := Subgroup.relIndex_mul_index (treeState_H_le_succ A l hl u hi C hC 0)
      rw [← hmul]
      exact hbr.trans (Nat.le_mul_of_pos_right _ Subgroup.index_pos)
    exact h1.trans (index_le_of_le (treeState_H_antitone A l hl u hi C hC hmin))
  · have hge : 2 ^ (C * s) ≤ (treeState A l hl u hi C hC 0).H.index := Nat.le_of_not_lt hsmall
    exact hge.trans (index_le_of_le (treeState_H_antitone A l hl u hi C hC (Nat.zero_le r)))

end TreeSequence

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
