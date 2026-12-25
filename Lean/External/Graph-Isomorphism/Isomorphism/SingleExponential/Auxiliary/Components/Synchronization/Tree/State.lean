module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.State
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Root
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Hierarchy
public import GIMachine.First.Labels.Transform
public import GIMachine.First.Affine.Chart.Locate.Order

@[expose] public section

/-!
# Computing covering-tree states and depth via bounded iteration in RAM

Encodes each `NodeState` as `(done, p, k)` using `First.Labels.pair` with a
uniform `O(s^4)` bit-length bound from `Atom.Probe.space`. One transition step
builds the current `Deck`, reads `t = K.relIndex H` via `CoverRAM.Action.row_count`,
computes the crossing prefix, and updates `(p, k)` using `CoverRAM.global_list`
and `CoverRAM.section_list` followed by generator compression. Iterating with
`Word.iterate` yields random access to any level `treeState r` and locates
`treeDepth` via `firstFin`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate

section StateEncoding

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] [Finite W] {d : Hand}

/-- Wire encoding of a `NodeState`: `(done ? 1 : 0)` followed by the framed pair
of compressed permutation lists `(p, k)`. -/
def stateBits (q : Comparison p G X W) {A : Demand q.P q.R q.x.val q.y.val d}
    (S : NodeState A q.gens q.top q.u) : Bits :=
  Codec.nat.put (if S.done then 1 else 0) ++
    First.Labels.pair
      ((Codec.permutation (Fintype.card X)).list.put (S.p.map q.u))
      ((Codec.permutation (Fintype.card X)).list.put (S.k.map q.u))

/-- Uniform bit-length upper bound for `stateBits`, depending only on `s = Fintype.card X`. -/
def stateCap (s : ℕ) : ℕ :=
  3 * Atom.Probe.space s (s * s) + 3

theorem stateBits_length (q : Comparison p G X W) {A : Demand q.P q.R q.x.val q.y.val d}
    (S : NodeState A q.gens q.top q.u) :
    (stateBits q S).length ≤ stateCap (Fintype.card X) := by
  have hp : ((Codec.permutation (Fintype.card X)).list.put (S.p.map q.u)).length ≤
      Atom.Probe.space (Fintype.card X) (Fintype.card X * Fintype.card X) := by
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact S.p_len
  have hk : ((Codec.permutation (Fintype.card X)).list.put (S.k.map q.u)).length ≤
      Atom.Probe.space (Fintype.card X) (Fintype.card X * Fintype.card X) := by
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact S.k_len
  have htag : (Codec.nat.put (if S.done then 1 else 0)).length ≤ 2 := by
    cases S.done <;> simp [Codec.nat_length]
  rw [stateBits, stateCap, List.length_append, First.Labels.pair_length]
  omega

end StateEncoding

section StateRAM

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

omit [∀ i, DecidableEq (X i)] in
theorem stateCap_num (hs : Num Γ (fun i => Fintype.card (X i))) :
    Num Γ (fun i => stateCap (Fintype.card (X i))) :=
  ((Num.const Γ 3).mul (Atom.Probe.space_num hs (hs.mul hs))).add (Num.const Γ 3)

/-- Unpack `(done, p, k)` from an encoded `stateBits` word. -/
theorem stateBits_read {S : ∀ i, NodeState (A i) (q i).gens (q i).top (q i).u}
    (hw : Word Γ (fun i => stateBits (q i) (S i))) :
    Num Γ (fun i => bit ((S i).done = true)) ∧
      PermList Γ (fun i => (S i).p.map (q i).u) ∧
      PermList Γ (fun i => (S i).k.map (q i).u) := by
  have hnat := First.Labels.readNat hw
  have hpair := First.Labels.readPair hnat.2
  refine ⟨hnat.1.congr fun i => ?_, hpair.1, hpair.2⟩
  cases (S i).done <;> simp [bit]

/-- Pack `(done, p, k)` into `stateBits`. -/
theorem stateBits_write {S : ∀ i, NodeState (A i) (q i).gens (q i).top (q i).u}
    (hd : Num Γ (fun i => if (S i).done then 1 else 0))
    (hp : PermList Γ (fun i => (S i).p.map (q i).u))
    (hk : PermList Γ (fun i => (S i).k.map (q i).u)) :
    Word Γ (fun i => stateBits (q i) (S i)) :=
  hd.put.append (First.Labels.writePair hp hk)

variable [∀ i, Finite (G i)]

/-- Displayed coset deck `S.deck` from `p`. -/
theorem stateDeckDisplay (h : Listed Γ q d A)
    {S : ∀ i, NodeState (A i) (q i).gens (q i).top (q i).u}
    (hp : PermList Γ (fun i => (S i).p.map (q i).u)) :
    CoverRAM.Display Γ (fun i => (q i).u) (fun i => (S i).deck) :=
  CoverRAM.build (fun i => (q i).u) (fun i => (q i).faithful)
    (fun i => (q i).gens) (fun i => (q i).top)
    (fun i => (S i).H) (fun i => (S i).p) (fun i => (S i).hp)
    (fun i => (S i).H_index_le_sq)
    h.known.degree
    ((h.action.count.mul h.action.count).congr fun i => (sq (A i).n).symm)
    h.known.labels hp

/-- Displayed leaf-occurrence deck `S.leafDeck` from `k`. -/
theorem stateLeafDeckDisplay (h : Listed Γ q d A)
    {S : ∀ i, NodeState (A i) (q i).gens (q i).top (q i).u}
    (hk : PermList Γ (fun i => (S i).k.map (q i).u)) :
    CoverRAM.Display Γ (fun i => (q i).u) (fun i => (S i).leafDeck) :=
  CoverRAM.build (fun i => (q i).u) (fun i => (q i).faithful)
    (fun i => (q i).gens) (fun i => (q i).top)
    (fun i => (S i).K) (fun i => (S i).k) (fun i => (S i).hk)
    (fun i => (S i).K_index_le_sq)
    h.known.degree
    ((h.action.count.mul h.action.count).congr fun i => (sq (A i).n).symm)
    h.known.labels hk

/-- Observable leaf-per-node count `S.K.relIndex S.H` via `CoverRAM.Action.row_count`. -/
theorem stateTNum (h : Listed Γ q d A)
    {S : ∀ i, NodeState (A i) (q i).gens (q i).top (q i).u}
    (hp : PermList Γ (fun i => (S i).p.map (q i).u)) :
    Num Γ (fun i => (S i).K.relIndex (S i).H) :=
  (h.action.row_count (stateDeckDisplay h hp) (fun i => (A i).first) (Num.const Γ 0)
    (fun i => deckBase (S i).deck)).congr fun i => (S i).deck_t_eq (deckBase (S i).deck)

/-- Compute the encoded successor state `S.subdivide` in RAM when `R < S.K.relIndex S.H`. -/
theorem stateSubdivideWord (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    {S : ∀ i, NodeState (A i) (q i).gens (q i).top (q i).u}
    (hp : PermList Γ (fun i => (S i).p.map (q i).u))
    (hk : PermList Γ (fun i => (S i).k.map (q i).u))
    (R : α → ℕ) (hR_num : Num Γ R)
    (hR : ∀ i, 2 ^ (8 * Fintype.card (X i)) ≤ R i)
    (hlt : ∀ i, R i < (S i).K.relIndex (S i).H) :
    Word Γ (fun i => stateBits (q i) ((S i).subdivide (q i).faithful (R i) (hR i) (hlt i))) := by
  have hR1 : ∀ i, 1 ≤ R i := fun i =>
    (Nat.one_le_two_pow (n := 8 * Fintype.card (X i))).trans (hR i)
  have hlow := CoverRAM.lower (fun i => (q i).u) (fun i => (S i).hierarchy) hk
  have hup := CoverRAM.upper (fun i => (q i).u) (fun i => (S i).hierarchy) hp
  have hp_raw := CoverRAM.global_list (fun i => (q i).u) (fun i => (q i).faithful)
    (fun i => (S i).K) (fun i => (S i).H)
    (fun i => (S i).hierarchy.lower) (fun _ => inside_top _ _ _)
    (fun i => (S i).hierarchy.upper) (fun _ => inside_top _ _ _)
    hR1 (fun i => (hlt i).le) h.known.degree hb hR_num hlow hup
  have hp' : PermList Γ (fun i => ((S i).nextHList (q i).faithful (hlt i).le).map (q i).u) :=
    Word.congr (hp_raw.compressed h.known.degree) fun i =>
      congrArg (Codec.permutation _).list.put
        (Window.compress_map (q i).u (q i).faithful groupMember_spec groupMember_spec _)
  have hcut : Num Γ (fun i => (S i).cutPrefix (q i).faithful (hlt i).le) :=
    CoverRAM.crossing_num
      (fun i => (q i).u.comp (S i).H.subtype)
      (fun i => (S i).K.subgroupOf (S i).H)
      (fun i => (S i).hierarchy.lower) (fun _ => inside_top _ _ _)
      h.known.degree hb hlow
      (fun i => (S i).hierarchy.upper) (fun _ => inside_top _ _ _) hup
      hR_num hR1 (fun i => (q i).faithful.comp Subtype.val_injective) (fun i => (hlt i).le)
  have hk_in : PermList Γ (fun i =>
      (inside (S i).K (S i).k (S i).hk).map ((q i).u.comp (S i).K.subtype)) := by
    apply Word.congr hk
    intro i
    apply congrArg (Codec.permutation _).list.put
    dsimp only
    conv => lhs; rw [← inside_map (S i).K (S i).k (S i).hk, List.map_map]
    rfl
  have hk_sec := CoverRAM.section_list
    (fun i => (q i).u.comp (S i).K.subtype) h.known.degree hcut hb
    (fun i => inside (S i).K (S i).k (S i).hk) hk_in
  have hk_map : PermList Γ (fun i =>
      ((sections ((q i).u.comp (S i).K.subtype) ((S i).cutPrefix (q i).faithful (hlt i).le)
        (inside (S i).K (S i).k (S i).hk)).map (S i).K.subtype).map (q i).u) := by
    apply Word.congr hk_sec
    intro i
    apply congrArg (Codec.permutation _).list.put
    dsimp only
    rw [List.map_map]
    rfl
  have hk' : PermList Γ (fun i => ((S i).nextKList (q i).faithful (hlt i).le).map (q i).u) :=
    Word.congr (hk_map.compressed h.known.degree) fun i =>
      congrArg (Codec.permutation _).list.put
        (Window.compress_map (q i).u (q i).faithful groupMember_spec groupMember_spec _)
  exact stateBits_write (S := fun i => (S i).subdivide (q i).faithful (R i) (hR i) (hlt i))
    (Num.const Γ 0) hp' hk'

/-- Compute one uniform `NodeState.step` transition in RAM. -/
theorem stateStepWord (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    {S : ∀ i, NodeState (A i) (q i).gens (q i).top (q i).u}
    (hw : Word Γ (fun i => stateBits (q i) (S i)))
    (R : α → ℕ) (hR_num : Num Γ R)
    (hR : ∀ i, 2 ^ (8 * Fintype.card (X i)) ≤ R i) :
    Word Γ (fun i => stateBits (q i) ((S i).step (q i).faithful (R i) (hR i))) := by
  obtain ⟨hd, hp, hk⟩ := stateBits_read hw
  apply cases_word (P := fun i => (S i).done = true) hd
  · let e := @Subtype.val α (fun i => (S i).done = true)
    exact (hw.reindex e).congr fun i => by
      dsimp only [Function.comp_apply]
      rw [NodeState.step_done_true _ _ _ _ i.property]
  · let e := @Subtype.val α (fun i => ¬ (S i).done = true)
    have h' := h.reindex e
    have hb' := hb.reindex e
    have hp' := hp.reindex e
    have hk' := hk.reindex e
    have hR' := hR_num.reindex e
    have ht := stateTNum h' hp'
    have hle_bit : Num (Γ.reindex e) (fun i => bit ((S (e i)).K.relIndex (S (e i)).H ≤ R (e i))) := by
      apply (ht.iteLe hR' (Num.const _ 1) (Num.const _ 0)).congr
      intro i
      by_cases hc : (S (e i)).K.relIndex (S (e i)).H ≤ R (e i) <;> simp [bit, hc]
    apply cases_word (P := fun i => (S (e i)).K.relIndex (S (e i)).H ≤ R (e i)) hle_bit
    · let e₂ := @Subtype.val _ (fun i => (S (e i)).K.relIndex (S (e i)).H ≤ R (e i))
      have hres := (Num.const ((Γ.reindex e).reindex e₂) 1).put.append
        (First.Labels.writePair (hp'.reindex e₂) (hk'.reindex e₂))
      refine hres.congr fun i => ?_
      have hnd : (S (e (e₂ i))).done = false := Bool.eq_false_iff.mpr (e₂ i).property
      have hle : (S (e (e₂ i))).K.relIndex (S (e (e₂ i))).H ≤ R (e (e₂ i)) := i.property
      have hst : (S (e (e₂ i))).step (q (e (e₂ i))).faithful (R (e (e₂ i))) (hR (e (e₂ i))) =
          { S (e (e₂ i)) with done := true } := by
        unfold NodeState.step
        rw [hnd, ite_eq_right (by decide), dite_eq_left hle]
      change stateBits (q (e (e₂ i))) { S (e (e₂ i)) with done := true } =
        stateBits (q (e (e₂ i)))
          ((S (e (e₂ i))).step (q (e (e₂ i))).faithful (R (e (e₂ i))) (hR (e (e₂ i))))
      rw [hst]
    · let e₂ := @Subtype.val _ (fun i => ¬ (S (e i)).K.relIndex (S (e i)).H ≤ R (e i))
      have hlt : ∀ i, R (e (e₂ i)) < (S (e (e₂ i))).K.relIndex (S (e (e₂ i))).H :=
        fun i => Nat.lt_of_not_ge i.property
      have hsub := stateSubdivideWord (h'.reindex e₂) (hb'.reindex e₂)
        (hp'.reindex e₂) (hk'.reindex e₂)
        (fun i => R (e (e₂ i))) (hR'.reindex e₂) (fun i => hR (e (e₂ i))) hlt
      refine hsub.congr fun i => ?_
      have hnd : (S (e (e₂ i))).done = false := Bool.eq_false_iff.mpr (e₂ i).property
      have hnot : ¬ (S (e (e₂ i))).K.relIndex (S (e (e₂ i))).H ≤ R (e (e₂ i)) := i.property
      have hst : (S (e (e₂ i))).step (q (e (e₂ i))).faithful (R (e (e₂ i))) (hR (e (e₂ i))) =
          (S (e (e₂ i))).subdivide (q (e (e₂ i))).faithful (R (e (e₂ i))) (hR (e (e₂ i))) (hlt i) := by
        unfold NodeState.step
        rw [hnd, ite_eq_right (by decide), dite_eq_right hnot]
      change stateBits (q (e (e₂ i)))
          ((S (e (e₂ i))).subdivide (q (e (e₂ i))).faithful (R (e (e₂ i))) (hR (e (e₂ i))) (hlt i)) =
        stateBits (q (e (e₂ i)))
          ((S (e (e₂ i))).step (q (e (e₂ i))).faithful (R (e (e₂ i))) (hR (e (e₂ i))))
      rw [hst]

/-- Encoded root state `treeState 0`. -/
theorem rootStateWord (h : Listed Γ q d A) :
    Word Γ (fun i => stateBits (q i)
      (NodeState.root (A i) (q i).gens (q i).top (q i).u (q i).faithful)) :=
  stateBits_write (S := fun i => NodeState.root (A i) (q i).gens (q i).top (q i).u (q i).faithful)
    (Num.const Γ 0) (rootCenterGensWord h) (rootLeafGensWord h)

omit [∀ i, DecidableEq (X i)] in
/-- Observable `2 ^ (k * Fintype.card (X i))` for a fixed constant `k : ℕ`. -/
theorem expBudgetNum (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) (k : ℕ) :
    Num Γ (fun i => 2 ^ (k * Fintype.card (X i))) :=
  (Locate.power hb k).congr fun i => by rw [← pow_mul, Nat.mul_comm (Fintype.card (X i)) k]

omit [∀ i, Finite (G i)] in
/-- Observable root threshold `rootThreshold A s C`. -/
theorem rootThresholdNum (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) (C : ℕ) :
    Num Γ (fun i => rootThreshold (A i) (Fintype.card (X i)) C) := by
  have hu := rootCentersNum h
  have hR0 := expBudgetNum hb C
  have hR1 := expBudgetNum hb 8
  exact hu.iteLt hR0 hR0 hR1

/-- Random access to the encoded `NodeState` at ANY observable level `r : α → ℕ` via `Word.iterate`. -/
theorem treeStateWord (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (C : ℕ) (hC : 8 ≤ C)
    (r : α → ℕ) (hr : Num Γ r) :
    Word Γ (fun i => stateBits (q i)
      (treeState (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (r i))) := by
  apply cases_word (P := fun i => r i = 0) (bit_isZero hr)
  · let e := @Subtype.val α (fun i => r i = 0)
    exact (rootStateWord (h.reindex e)).congr fun i => by
      rw [i.property, treeState_zero]
  · let e := @Subtype.val α (fun i => ¬ r i = 0)
    have h' := h.reindex e
    have hb' := hb.reindex e
    have hr' := hr.reindex e
    have hs1 : Word (Γ.reindex e) (fun i => stateBits (q (e i))
        (treeState (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful C hC 1)) :=
      stateStepWord h' hb' (rootStateWord h')
        (fun i => rootThreshold (A (e i)) (Fintype.card (X (e i))) C)
        (rootThresholdNum h' hb' C) (fun i => rootThreshold_ge (A (e i)) _ C hC)
    let v : Subtype (fun i => ¬ r i = 0) → ℕ → Bits := fun i k =>
      stateBits (q (e i))
        (treeState (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful C hC (k + 1))
    let Δ := ((Γ.reindex e).reindex (@Prod.fst _ ℕ)).adjoin (fun z => v z.1 z.2)
    have hΔ : Listed Δ (fun z => q (e z.1)) d (fun z => A (e z.1)) :=
      h'.weaken ⟨some, fun _ _ => rfl⟩
    have hbΔ : Num Δ (fun z => 2 ^ Fintype.card (X (e z.1))) :=
      hb'.weaken ⟨some, fun _ _ => rfl⟩
    have hold : Word Δ (fun z => v z.1 z.2) := Word.input Δ none
    have hstep : Word Δ (fun z => v z.1 (z.2 + 1)) := by
      have hnext := stateStepWord hΔ hbΔ hold
        (fun z => 2 ^ (8 * Fintype.card (X (e z.1)))) (expBudgetNum hbΔ 8) (fun _ => le_rfl)
      exact hnext.congr fun z => by
        dsimp only [v]
        rw [← treeState_succ_succ]
    have hrun := Word.iterate (v := v) hs1 (hr'.sub (Num.const _ 1)) hstep
      (stateCap_num h'.known.degree) (fun i _ _ => stateBits_length (q (e i)) _)
    exact hrun.congr fun i => by
      dsimp only [v, Function.comp_apply]
      have hpos : 1 ≤ r (e i) := Nat.pos_of_ne_zero i.property
      rw [Nat.sub_add_cancel hpos]

/-- Displayed parent deck `(treeState r).deck` at any observable level `r`. -/
theorem treeDeckDisplay (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (C : ℕ) (hC : 8 ≤ C)
    (r : α → ℕ) (hr : Num Γ r) :
    CoverRAM.Display Γ (fun i => (q i).u)
      (fun i => (treeState (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (r i)).deck) :=
  stateDeckDisplay h (stateBits_read (treeStateWord h hb C hC r hr)).2.1

/-- Displayed leaf-occurrence deck `(treeState r).leafDeck` at any observable level `r`. -/
theorem treeLeafDeckDisplay (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (C : ℕ) (hC : 8 ≤ C)
    (r : α → ℕ) (hr : Num Γ r) :
    CoverRAM.Display Γ (fun i => (q i).u)
      (fun i => (treeState (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (r i)).leafDeck) :=
  stateLeafDeckDisplay h (stateBits_read (treeStateWord h hb C hC r hr)).2.2

/-- Locate the bottom level `treeDepth` in RAM via `firstFin`. -/
theorem treeDepthNum (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i))
    (C : ℕ) (hC : 8 ≤ C) :
    Num Γ (fun i => (treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i)).val) := by
  let n := fun i => (A i).n
  have hw := treeStateWord (h.liftFin n) (hb.liftFin n) C hC
    (fun z => z.2.val + 1) ((Num.finIndex Γ n).add (Num.const _ 1))
  have hdone := (stateBits_read hw).1
  exact firstFin
    (p := fun i (j : Fin (n i)) =>
      (treeState (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (j.val + 1)).done = true)
    h.action.count hdone
    (fun i => treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i))
    (fun i => treeDepth_done (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i))
    (fun i j hj => by
      rw [treeDepth_before (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i) j.val hj]
      decide)

end StateRAM

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
