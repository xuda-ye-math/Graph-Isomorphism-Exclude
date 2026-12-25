module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Trace

@[expose] public section

/-!
# Displayed walk maps and costs

Render the algebra map and the cost along chosen walks and arrivals.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components

noncomputable section

section PureWalk

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C)

/-- Prefix of a walk, clamped to the whole walk beyond its length. -/
def walkPre {i j : I} (w : N.Walk i j) (r : ℕ) : Σ k, N.Walk i k :=
  if h : r ≤ w.length then walkPrefix N w r h else ⟨j, w⟩

theorem walkPre_of_le {i j : I} (w : N.Walk i j) (r : ℕ) (hr : r ≤ w.length) :
    walkPre N w r = walkPrefix N w r hr := by
  unfold walkPre
  simp only [hr, ↓reduceDIte]

theorem walkPre_zero {i j : I} (w : N.Walk i j) : walkPre N w 0 = ⟨i, .nil i⟩ :=
  (walkPre_of_le N w 0 (Nat.zero_le _)).trans (walkPrefix_zero N w)

theorem walkPre_end {i j : I} (w : N.Walk i j) : walkPre N w w.length = ⟨j, w⟩ :=
  (walkPre_of_le N w _ le_rfl).trans (walkPrefix_end N w)

theorem walkPre_step {i j : I} (w : N.Walk i j) (r : ℕ) (hr : r < w.length) :
    ∃ e : N.adj (walkPre N w r).1 (walkPre N w (r + 1)).1,
      walkPre N w (r + 1) = ⟨_, (walkPre N w r).2.push e⟩ := by
  rw [walkPre_of_le N w r hr.le, walkPre_of_le N w (r + 1) hr]
  exact walkPrefix_step N w r hr

theorem walkPre_fst_get {i j : I} (w : N.Walk i j) (r : ℕ) (hr : r ≤ w.length) :
    (walkPre N w r).1 = (walkVerts N w).get ⟨r, by rw [walkVerts_length]; omega⟩ := by
  rw [walkPre_of_le N w r hr]
  exact walkPrefix_fst N w r hr

theorem nil_arc_map (i : I) (x : C i) : (Network.Walk.nil (N := N) i).arc.map x = x := by
  rw [Network.Walk.arc]
  rfl

theorem nil_arc_cost (i : I) (t : Bool) (g : G) :
    ((Network.Walk.nil (N := N) i).arc.cost t g).val = 1 := by
  rw [Network.Walk.arc]
  rfl

theorem push_arc_map {i j k : I} (a : N.Walk i j) (e : N.adj j k) (x : C i) :
    (a.push e).arc.map x = (N.arc e).map (a.arc.map x) := by
  rw [Network.Walk.arc]
  rfl

theorem push_arc_cost {i j k : I} (a : N.Walk i j) (e : N.adj j k) (t : Bool) (g : G) :
    ((a.push e).arc.cost t g).val =
      (N.arc e).map (a.arc.cost t g).val * ((N.arc e).cost t g).val := by
  rw [Network.Walk.arc]
  rfl

end PureWalk

section BFSAndWalkRAM

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]

private theorem corner_size_le_ambient {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (v : Vertex q.P q.R) :
    (qVBasis q v).1 ≤ q.ambient.1 := by
  let _ : Module.Finite (ZMod p) W := Module.Finite.of_basis q.ambient.2
  have h1 : (qVBasis q v).1 = finrank (ZMod p) (Corner v.2) :=
    ((finrank_eq_card_basis (qVBasis q v).2).trans (Fintype.card_fin _)).symm
  rw [h1, ← q.width]
  let inc : Corner v.2 →ₗ[ZMod p] (q.side v.1).coeff :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change ((algebraMap (ZMod p) ((q.side v.1).coeff) c) * v.2.val) * x.val = c • x.val
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
          ((Subsemigroup.mem_corner_iff v.2.property.1).mp x.property).1] }
  let f : Corner v.2 →ₗ[ZMod p] W := ((q.side v.1).coeff.val.toLinearMap).comp inc
  have hinj : Function.Injective f :=
    Subtype.val_injective.comp Subtype.val_injective
  exact LinearMap.finrank_le_finrank_of_injective hinj

private theorem vector_length_le {p n : ℕ} [Fact p.Prime] {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] (b : Basis (Fin n) (ZMod p) V) (x : V) :
    (vector b x).length ≤ n + 1 + n * p := by
  have hlen : (Elimination.values (axes b).tests x).length = n := by
    simp [Elimination.values, axes, Coordinates.fromBasis]
  have hbd : ∀ c ∈ Elimination.values (axes b).tests x, c + 1 ≤ p := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    exact ZMod.val_lt (t x)
  have h := Codec.nat.list_length_le (Elimination.values (axes b).tests x) p
    (fun c hc => by rw [Codec.nat_length]; exact hbd c hc)
  simpa [vector, Elimination.row, hlen] using h

private theorem columns_length_le {p n m : ℕ} [Fact p.Prime] {V W : Type}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) W) (T : V → W) :
    (BasisRAM.columns b c T).length ≤ n + 1 + n * (m + 1 + m * p) := by
  have hlen : ((axes b).gens.map T).length = n := by
    simp [axes, Coordinates.fromBasis]
  have h := Codec.nat.list.list_length_le
    (((axes b).gens.map T).map (Elimination.values (axes c).tests)) (m + 1 + m * p)
    (fun r hr => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
      exact vector_length_le c y)
  have hlen2 : (((axes b).gens.map T).map (Elimination.values (axes c).tests)).length = n := by
    rw [List.length_map, hlen]
  rw [hlen2] at h
  exact h

private theorem walkPrefix_columns_eq {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [DecidableEq G] [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual)
    {u : Vertex q.P q.R} {P Q : Σ k, (qNet q hf he).Walk u k} (hPQ : P = Q) :
    BasisRAM.columns (qVBasis q u).2 (qVBasis q P.1).2 P.2.arc.map.toLinearMap =
      BasisRAM.columns (qVBasis q u).2 (qVBasis q Q.1).2 Q.2.arc.map.toLinearMap := by
  subst hPQ; rfl

private theorem walkPrefix_cost_eq {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [DecidableEq G] [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual)
    {u : Vertex q.P q.R} {P Q : Σ k, (qNet q hf he).Walk u k} (hPQ : P = Q)
    (t : Bool) (g : G) :
    vector (qVBasis q P.1).2 (P.2.arc.cost t g).val =
      vector (qVBasis q Q.1).2 (Q.2.arc.cost t g).val := by
  subst hPQ; rfl

theorem walkPre_idx {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [DecidableEq G] [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {hf : q.full} {he : q.individual}
    {u v : Vertex q.P q.R} (w : (qNet q hf he).Walk u v) (r : ℕ) (hr : r ≤ w.length) :
    (walkIdxList q w).getD r 0 = ((qVNum q).symm (walkPre (qNet q hf he) w r).1).val := by
  rw [List.getD_eq_getElem _ _ (by rw [walkIdxList_length]; omega)]
  simp only [walkIdxList, List.getElem_map]
  rw [walkPre_fst_get _ w r hr]
  rfl

private theorem columns_refl {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [DecidableEq G] [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) (u : Vertex q.P q.R) :
    BasisRAM.columns (qVBasis q u).2 (qVBasis q u).2
        (Network.Walk.nil (N := qNet q hf he) u).arc.map.toLinearMap =
      matrix (qVBasis q u).2 (axes (qVBasis q u).2).gens := by
  have hfun : (⇑(Network.Walk.nil (N := qNet q hf he) u).arc.map.toLinearMap :
      Corner u.2 → Corner u.2) = id :=
    funext fun x => nil_arc_map (qNet q hf he) u x
  refine (congrArg (BasisRAM.columns (qVBasis q u).2 (qVBasis q u).2) hfun).trans ?_
  change matrix (qVBasis q u).2 ((axes (qVBasis q u).2).gens.map id) =
    matrix (qVBasis q u).2 (axes (qVBasis q u).2).gens
  rw [List.map_id]

section Prefixes

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [DecidableEq G] [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual)
    {u v : Vertex q.P q.R} (w : (qNet q hf he).Walk u v)

theorem zero_columns_eq :
    matrix (qVBasis q u).2 (axes (qVBasis q u).2).gens =
      BasisRAM.columns (qVBasis q u).2 (qVBasis q (walkPre (qNet q hf he) w 0).1).2
        (walkPre (qNet q hf he) w 0).2.arc.map.toLinearMap :=
  (columns_refl q hf he u).symm.trans
    (walkPrefix_columns_eq q hf he (P := ⟨u, .nil u⟩) (Q := walkPre (qNet q hf he) w 0)
      (walkPre_zero (qNet q hf he) w).symm)

theorem step_columns_eq (r : ℕ) (hr : r < w.length) :
    BasisRAM.columns (qVBasis q u).2 (qVBasis q (walkPre (qNet q hf he) w (r + 1)).1).2
        ((walkPre (qNet q hf he) w r).2.push
          (walkPre_step (qNet q hf he) w r hr).choose).arc.map.toLinearMap =
      BasisRAM.columns (qVBasis q u).2 (qVBasis q (walkPre (qNet q hf he) w (r + 1)).1).2
        (walkPre (qNet q hf he) w (r + 1)).2.arc.map.toLinearMap :=
  walkPrefix_columns_eq q hf he
    (P := ⟨_, (walkPre (qNet q hf he) w r).2.push (walkPre_step (qNet q hf he) w r hr).choose⟩)
    (Q := walkPre (qNet q hf he) w (r + 1))
    (walkPre_step (qNet q hf he) w r hr).choose_spec.symm

theorem end_columns_eq :
    BasisRAM.columns (qVBasis q u).2 (qVBasis q (walkPre (qNet q hf he) w w.length).1).2
        (walkPre (qNet q hf he) w w.length).2.arc.map.toLinearMap =
      BasisRAM.columns (qVBasis q u).2 (qVBasis q v).2 w.arc.map.toLinearMap :=
  walkPrefix_columns_eq q hf he (P := walkPre (qNet q hf he) w w.length) (Q := ⟨v, w⟩)
    (walkPre_end (qNet q hf he) w)

theorem zero_cost_eq (t : Bool) (g : G) :
    vector (qVBasis q u).2 (1 : Corner u.2) =
      vector (qVBasis q (walkPre (qNet q hf he) w 0).1).2
        ((walkPre (qNet q hf he) w 0).2.arc.cost t g).val :=
  (congrArg (vector (qVBasis q u).2) (nil_arc_cost (qNet q hf he) u t g).symm).trans
    (walkPrefix_cost_eq q hf he (P := ⟨u, .nil u⟩) (Q := walkPre (qNet q hf he) w 0)
      (walkPre_zero (qNet q hf he) w).symm t g)

theorem step_cost_eq (r : ℕ) (hr : r < w.length) (t : Bool) (g : G) :
    vector (qVBasis q (walkPre (qNet q hf he) w (r + 1)).1).2
        (((walkPre (qNet q hf he) w r).2.push
          (walkPre_step (qNet q hf he) w r hr).choose).arc.cost t g).val =
      vector (qVBasis q (walkPre (qNet q hf he) w (r + 1)).1).2
        ((walkPre (qNet q hf he) w (r + 1)).2.arc.cost t g).val :=
  walkPrefix_cost_eq q hf he
    (P := ⟨_, (walkPre (qNet q hf he) w r).2.push (walkPre_step (qNet q hf he) w r hr).choose⟩)
    (Q := walkPre (qNet q hf he) w (r + 1))
    (walkPre_step (qNet q hf he) w r hr).choose_spec.symm t g

theorem end_cost_eq (t : Bool) (g : G) :
    vector (qVBasis q (walkPre (qNet q hf he) w w.length).1).2
        ((walkPre (qNet q hf he) w w.length).2.arc.cost t g).val =
      vector (qVBasis q v).2 (w.arc.cost t g).val :=
  walkPrefix_cost_eq q hf he (P := walkPre (qNet q hf he) w w.length) (Q := ⟨v, w⟩)
    (walkPre_end (qNet q hf he) w) t g

end Prefixes

private theorem vertex_center_eq {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {a b : Vertex P R} (h : a = b) : a.2.val.val = b.2.val.val := by
  subst h; rfl

omit [∀ i, DecidableEq (G i)] in
/-- Side bit of a vertex whose number is displayed. -/
theorem vertexSideOf (h : Known Γ q) (v : ∀ i, Vertex (q i).P (q i).R)
    (hv : Num Γ (fun i => ((qVNum (q i)).symm (v i)).val)) :
    Num Γ (fun i => bit ((v i).1 = .right)) :=
  (vertexIsRightBit h (fun i => (qVNum (q i)).symm (v i)) hv).congr fun i =>
    congrArg (fun x : Vertex (q i).P (q i).R => bit (x.1 = .right))
      (Equiv.apply_symm_apply _ _)

omit [∀ i, DecidableEq (G i)] in
/-- Central idempotent of a vertex whose number is displayed. -/
theorem vertexCenterOf (h : Known Γ q) (v : ∀ i, Vertex (q i).P (q i).R)
    (hv : Num Γ (fun i => ((qVNum (q i)).symm (v i)).val)) :
    Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val) :=
  (vertexCenterWord h (fun i => (qVNum (q i)).symm (v i)) hv).congr fun i =>
    congrArg (vector (q i).ambient.2) (vertex_center_eq (Equiv.apply_symm_apply _ _))

/-- Number of edges of a displayed walk. -/
theorem walkLengthNum {hf : ∀ i, (q i).full} {he : ∀ i, (q i).individual}
    {u v : ∀ i, Vertex (q i).P (q i).R}
    (w : ∀ i, (qNet (q i) (hf i) (he i)).Walk (u i) (v i))
    (hw : Word Γ (fun i => Codec.nat.list.put (walkIdxList (q i) (w i)))) :
    Num Γ (fun i => (w i).length) := by
  refine ((First.Restrict.count_num hw).sub (Num.const _ 1)).congr fun i => ?_
  rw [walkIdxList_length]
  rfl

/-- Extend a displayed walk map by one edge. -/
theorem arcStepMap (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (u a b : ∀ i, Vertex (q i).P (q i).R)
    (hu : Shown Γ (fun i => (qVBasis (q i) (u i)).2))
    (hsa : Num Γ (fun i => bit ((a i).1 = .right)))
    (hsb : Num Γ (fun i => bit ((b i).1 = .right)))
    (hca : Word Γ (fun i => vector (q i).ambient.2 (a i).2.val.val))
    (hcb : Word Γ (fun i => vector (q i).ambient.2 (b i).2.val.val))
    (P : ∀ i, (qNet (q i) (hf i) (he i)).Walk (u i) (a i))
    (e : ∀ i, (qNet (q i) (hf i) (he i)).adj (a i) (b i))
    (prev : Word Γ (fun i => BasisRAM.columns (qVBasis (q i) (u i)).2 (qVBasis (q i) (a i)).2
      (P i).arc.map.toLinearMap)) :
    Word Γ (fun i => BasisRAM.columns (qVBasis (q i) (u i)).2 (qVBasis (q i) (b i)).2
      ((P i).push (e i)).arc.map.toLinearMap) := by
  have hEdge := edgeArcMap h hf he a b hsa hsb hca hcb e
  have hPrevMap : BasisRAM.Map Γ
      (fun i => (qVBasis (q i) (u i)).2) (fun i => (qVBasis (q i) (a i)).2)
      (fun i => (P i).arc.map.toLinearMap) := ⟨hu, hEdge.source, prev⟩
  refine (hPrevMap.thenMap hEdge).images.congr fun i => ?_
  have hfun : (⇑(((qNet (q i) (hf i) (he i)).arc (e i)).map.toLinearMap ∘ₗ
      (P i).arc.map.toLinearMap) : Corner (u i).2 → Corner (b i).2) =
      ⇑((P i).push (e i)).arc.map.toLinearMap :=
    funext fun x => (push_arc_map (qNet (q i) (hf i) (he i)) (P i) (e i) x).symm
  exact congrArg (BasisRAM.columns (qVBasis (q i) (u i)).2 (qVBasis (q i) (b i)).2) hfun

/-- Extend a displayed walk cost by one edge. -/
theorem arcStepCost (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (u a b : ∀ i, Vertex (q i).P (q i).R)
    (hsa : Num Γ (fun i => bit ((a i).1 = .right)))
    (hsb : Num Γ (fun i => bit ((b i).1 = .right)))
    (hca : Word Γ (fun i => vector (q i).ambient.2 (a i).2.val.val))
    (hcb : Word Γ (fun i => vector (q i).ambient.2 (b i).2.val.val))
    (P : ∀ i, (qNet (q i) (hf i) (he i)).Walk (u i) (a i))
    (e : ∀ i, (qNet (q i) (hf i) (he i)).adj (a i) (b i))
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i)))
    (prev : Word Γ (fun i => vector (qVBasis (q i) (a i)).2 ((P i).arc.cost t (g i)).val)) :
    Word Γ (fun i => vector (qVBasis (q i) (b i)).2
      (((P i).push (e i)).arc.cost t (g i)).val) := by
  have hEdgeMap := edgeArcMap h hf he a b hsa hsb hca hcb e
  have hEdgeCost := edgeArcCost h hf he a b hsa hca hcb e t g hg
  have hRingB := vertexCornerRing h b hsb hcb
  refine (hRingB.mul _ _ (hEdgeMap.apply _ prev) hEdgeCost).congr fun i => ?_
  exact congrArg (vector (qVBasis (q i) (b i)).2)
    (push_arc_cost (qNet (q i) (hf i) (he i)) (P i) (e i) t (g i)).symm

/-- Evaluate the algebra equivalence `w.arc.map` along any displayed walk `w` on abstract vertices. -/
theorem walkArcMap (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (u v : ∀ i, Vertex (q i).P (q i).R)
    (hsu : Num Γ (fun i => bit ((u i).1 = .right)))
    (hsv : Num Γ (fun i => bit ((v i).1 = .right)))
    (hcu : Word Γ (fun i => vector (q i).ambient.2 (u i).2.val.val))
    (hcv : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val))
    (w : ∀ i, (qNet (q i) (hf i) (he i)).Walk (u i) (v i))
    (hw : Word Γ (fun i => Codec.nat.list.put (walkIdxList (q i) (w i)))) :
    BasisRAM.Map Γ
      (fun i => (qVBasis (q i) (u i)).2)
      (fun i => (qVBasis (q i) (v i)).2)
      (fun i => (w i).arc.map.toLinearMap) := by
  have hru := vertexCornerRing h u hsu hcu
  have hrv := vertexCornerRing h v hsv hcv
  have hsh : Shown Γ (fun i => (qVBasis (q i) (u i)).2) := ⟨hru.prime, hru.size⟩
  refine ⟨hsh, ⟨hrv.prime, hrv.size⟩, ?_⟩
  have hL : Num Γ (fun i => (w i).length) := walkLengthNum w hw
  let st : α → ℕ → Bits := fun i r =>
    BasisRAM.columns (qVBasis (q i) (u i)).2
      (qVBasis (q i) (walkPre (qNet (q i) (hf i) (he i)) (w i) r).1).2
      (walkPre (qNet (q i) (hf i) (he i)) (w i) r).2.arc.map.toLinearMap
  have h0 : Word Γ (fun i => st i 0) := by
    refine hsh.basis.congr fun i => ?_
    exact zero_columns_eq (q i) (hf i) (he i) (w i)
  have hstep : Word ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
      (fun z => st z.1 (z.2.val + 1)) := by
    have hΔ : Known ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => q z.1) :=
      h.weaken (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩
    have hwΔ := Word.weaken hw
      (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
      (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩
    have hrΔ : Num ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => z.2.val) :=
      (Num.finIndex Γ fun i => (w i).length).weaken
        (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (e := id) ⟨some, fun _ _ => rfl⟩
    have hshΔ : Shown ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => (qVBasis (q z.1) (u z.1)).2) :=
      ⟨hru.prime.weaken
          (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
          (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩,
       hru.size.weaken
          (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
          (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩⟩
    have hA : Num ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => ((qVNum (q z.1)).symm
          (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) z.2.val).1).val) :=
      (natList_getD_num
        (Γ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (xs := fun z => walkIdxList (q z.1) (w z.1)) (m := fun z => (w z.1).length + 1)
        hwΔ (fun z => walkIdxList_length (q z.1) (w z.1))
        (fun z => ⟨z.2.val, Nat.lt_succ_of_lt z.2.isLt⟩) hrΔ).congr fun z =>
          walkPre_idx (q z.1) (w z.1) z.2.val z.2.isLt.le
    have hB : Num ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => ((qVNum (q z.1)).symm
          (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) (z.2.val + 1)).1).val) :=
      (natList_getD_num
        (Γ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (xs := fun z => walkIdxList (q z.1) (w z.1)) (m := fun z => (w z.1).length + 1)
        hwΔ (fun z => walkIdxList_length (q z.1) (w z.1))
        (fun z => ⟨z.2.val + 1, Nat.succ_lt_succ z.2.isLt⟩)
        (hrΔ.add (Num.const _ 1))).congr fun z =>
          walkPre_idx (q z.1) (w z.1) (z.2.val + 1) z.2.isLt
    have prev : Word ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => st z.1 z.2.val) :=
      Word.input ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val)) none
    have hnext := arcStepMap
      (Γ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
      (q := fun z => q z.1) hΔ (fun z => hf z.1) (fun z => he z.1) (fun z => u z.1)
      (fun z => (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) z.2.val).1)
      (fun z => (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) (z.2.val + 1)).1)
      hshΔ (vertexSideOf hΔ _ hA) (vertexSideOf hΔ _ hB)
      (vertexCenterOf hΔ _ hA) (vertexCenterOf hΔ _ hB)
      (fun z => (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) z.2.val).2)
      (fun z => (walkPre_step (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) z.2.val z.2.isLt).choose)
      prev
    refine hnext.congr fun z => ?_
    exact step_columns_eq (q z.1) (hf z.1) (he z.1) (w z.1) z.2.val z.2.isLt
  have hA : Num Γ (fun i => (q i).ambient.1) := h.algebra.size
  have hB : Num Γ (fun i => (q i).ambient.1 + 1 +
      (q i).ambient.1 * ((q i).ambient.1 + 1 + (q i).ambient.1 * p i)) :=
    (hA.add (Num.const _ 1)).add (hA.mul ((hA.add (Num.const _ 1)).add (hA.mul h.algebra.prime)))
  have hrun := Word.iterateFin (v := st) h0 hL hstep hB fun i r _ => by
    have h1 := columns_length_le
      (qVBasis (q i) (u i)).2
      (qVBasis (q i) (walkPre (qNet (q i) (hf i) (he i)) (w i) r).1).2
      (walkPre (qNet (q i) (hf i) (he i)) (w i) r).2.arc.map.toLinearMap
    have hdu := corner_size_le_ambient (q i) (u i)
    have hdv := corner_size_le_ambient (q i) (walkPre (qNet (q i) (hf i) (he i)) (w i) r).1
    have hm1 := Nat.add_le_add (Nat.add_le_add_right hdv 1) (Nat.mul_le_mul_right (p i) hdv)
    exact h1.trans (Nat.add_le_add (Nat.add_le_add_right hdu 1) (Nat.mul_le_mul hdu hm1))
  refine hrun.congr fun i => ?_
  exact end_columns_eq (q i) (hf i) (he i) (w i)

/-- Evaluate the unit cost `w.arc.cost t g` along any displayed walk `w` on abstract vertices. -/
theorem walkArcCost (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (u v : ∀ i, Vertex (q i).P (q i).R)
    (hsu : Num Γ (fun i => bit ((u i).1 = .right)))
    (hcu : Word Γ (fun i => vector (q i).ambient.2 (u i).2.val.val))
    (w : ∀ i, (qNet (q i) (hf i) (he i)).Walk (u i) (v i))
    (hw : Word Γ (fun i => Codec.nat.list.put (walkIdxList (q i) (w i))))
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (qVBasis (q i) (v i)).2
      ((w i).arc.cost t (g i)).val) := by
  have hru := vertexCornerRing h u hsu hcu
  have hL : Num Γ (fun i => (w i).length) := walkLengthNum w hw
  let st : α → ℕ → Bits := fun i r =>
    vector (qVBasis (q i) (walkPre (qNet (q i) (hf i) (he i)) (w i) r).1).2
      ((walkPre (qNet (q i) (hf i) (he i)) (w i) r).2.arc.cost t (g i)).val
  have h0 : Word Γ (fun i => st i 0) := by
    refine hru.one.congr fun i => ?_
    exact zero_cost_eq (q i) (hf i) (he i) (w i) t (g i)
  have hstep : Word ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
      (fun z => st z.1 (z.2.val + 1)) := by
    have hΔ : Known ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => q z.1) :=
      h.weaken (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩
    have hwΔ := Word.weaken hw
      (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
      (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩
    have hrΔ : Num ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => z.2.val) :=
      (Num.finIndex Γ fun i => (w i).length).weaken
        (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (e := id) ⟨some, fun _ _ => rfl⟩
    have hgΔ : Scan.Table ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => (q z.1).u (g z.1)) :=
      Word.weaken hg
        (Δ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩
    have hA : Num ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => ((qVNum (q z.1)).symm
          (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) z.2.val).1).val) :=
      (natList_getD_num
        (Γ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (xs := fun z => walkIdxList (q z.1) (w z.1)) (m := fun z => (w z.1).length + 1)
        hwΔ (fun z => walkIdxList_length (q z.1) (w z.1))
        (fun z => ⟨z.2.val, Nat.lt_succ_of_lt z.2.isLt⟩) hrΔ).congr fun z =>
          walkPre_idx (q z.1) (w z.1) z.2.val z.2.isLt.le
    have hB : Num ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => ((qVNum (q z.1)).symm
          (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) (z.2.val + 1)).1).val) :=
      (natList_getD_num
        (Γ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (xs := fun z => walkIdxList (q z.1) (w z.1)) (m := fun z => (w z.1).length + 1)
        hwΔ (fun z => walkIdxList_length (q z.1) (w z.1))
        (fun z => ⟨z.2.val + 1, Nat.succ_lt_succ z.2.isLt⟩)
        (hrΔ.add (Num.const _ 1))).congr fun z =>
          walkPre_idx (q z.1) (w z.1) (z.2.val + 1) z.2.isLt
    have prev : Word ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
        (fun z => st z.1 z.2.val) :=
      Word.input ((Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val)) none
    have hnext := arcStepCost
      (Γ := (Γ.bindFin fun i => (w i).length).adjoin (fun z => st z.1 z.2.val))
      (q := fun z => q z.1) hΔ (fun z => hf z.1) (fun z => he z.1) (fun z => u z.1)
      (fun z => (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) z.2.val).1)
      (fun z => (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) (z.2.val + 1)).1)
      (vertexSideOf hΔ _ hA) (vertexSideOf hΔ _ hB)
      (vertexCenterOf hΔ _ hA) (vertexCenterOf hΔ _ hB)
      (fun z => (walkPre (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) z.2.val).2)
      (fun z => (walkPre_step (qNet (q z.1) (hf z.1) (he z.1)) (w z.1) z.2.val z.2.isLt).choose)
      t (fun z => g z.1) hgΔ prev
    refine hnext.congr fun z => ?_
    exact step_cost_eq (q z.1) (hf z.1) (he z.1) (w z.1) z.2.val z.2.isLt t (g z.1)
  have hA : Num Γ (fun i => (q i).ambient.1) := h.algebra.size
  have hB : Num Γ (fun i => (q i).ambient.1 + 1 + (q i).ambient.1 * p i) :=
    (hA.add (Num.const _ 1)).add (hA.mul h.algebra.prime)
  have hrun := Word.iterateFin (v := st) h0 hL hstep hB fun i r _ => by
    have h1 := vector_length_le
      (qVBasis (q i) (walkPre (qNet (q i) (hf i) (he i)) (w i) r).1).2
      ((walkPre (qNet (q i) (hf i) (he i)) (w i) r).2.arc.cost t (g i)).val
    have hdv := corner_size_le_ambient (q i) (walkPre (qNet (q i) (hf i) (he i)) (w i) r).1
    exact h1.trans (Nat.add_le_add (Nat.add_le_add_right hdv 1) (Nat.mul_le_mul_right (p i) hdv))
  refine hrun.congr fun i => ?_
  exact end_cost_eq (q i) (hf i) (he i) (w i) t (g i)

/-- Evaluate `(qGuide.arc a).map` for a displayed arrival `a`. -/
theorem arrivalArcMap (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (u v k : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val))
    (hk : Num Γ (fun i => (k i).val))
    (hlast : ∀ i, (qNet (q i) (hf i) (he i)).Last (n i)
      (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) (k i))) :
    BasisRAM.Map Γ
      (fun i => (qVBasis (q i) (qVNum (q i) (u i))).2)
      (fun i => (qVBasis (q i) (qVNum (q i) (v i))).2)
      (fun i => ((qGuide (q i) (hf i) (he i)).arc
        (⟨qVNum (q i) (k i), hlast i⟩ : (qNet (q i) (hf i) (he i)).Arrival (n i)
          (qVNum (q i) (u i)) (qVNum (q i) (v i)))).map.toLinearMap) :=
  walkArcMap h hf he
    (fun i => qVNum (q i) (u i)) (fun i => qVNum (q i) (v i))
    (vertexIsRightBit h u hu) (vertexIsRightBit h v hv)
    (vertexCenterWord h u hu) (vertexCenterWord h v hv)
    (fun i => (qGuide (q i) (hf i) (he i)).walk ⟨qVNum (q i) (k i), hlast i⟩)
    (arrivalWalkWord h hf he n hn u v k hu hv hk hlast)

/-- Evaluate `(qGuide.arc a).cost t g` for a displayed arrival `a`. -/
theorem arrivalArcCost (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (u v k : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val))
    (hk : Num Γ (fun i => (k i).val))
    (hlast : ∀ i, (qNet (q i) (hf i) (he i)).Last (n i)
      (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) (k i)))
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (qVBasis (q i) (qVNum (q i) (v i))).2
      (((qGuide (q i) (hf i) (he i)).arc
        (⟨qVNum (q i) (k i), hlast i⟩ : (qNet (q i) (hf i) (he i)).Arrival (n i)
          (qVNum (q i) (u i)) (qVNum (q i) (v i)))).cost t (g i)).val) :=
  walkArcCost h hf he
    (fun i => qVNum (q i) (u i)) (fun i => qVNum (q i) (v i))
    (vertexIsRightBit h u hu) (vertexCenterWord h u hu)
    (fun i => (qGuide (q i) (hf i) (he i)).walk ⟨qVNum (q i) (k i), hlast i⟩)
    (arrivalWalkWord h hf he n hn u v k hu hv hk hlast)
    t g hg

end BFSAndWalkRAM

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
