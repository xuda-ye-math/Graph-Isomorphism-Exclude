module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Vertices
public import GITheory.Auxiliary.SingleExponential.Components.Rank

@[expose] public section

/-!
# Orientation and dimension bounds for an unequal-maps pair

Orienting a non-uniform pair `(v, w)` so that `|w^G| ≥ |v^G|` puts the
pair-orbit size below `|w^G|^2`. Every vertex in the orbit of `w` lies on
the same bipartite side, so its incident nonzero rectangles are pairwise
disjoint inside the charged invariant space `V`, and each contains an
injective copy of the simple corner at `w`. This bounds both the total
option dimension `r` and the first-endpoint dimension `d` by `t * r^2 ≤ m^2`
and `t * d^2 ≤ m^2`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Ideals Aggregate Module

namespace Network

section GenericOrbit

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C)

def vertexOrbit (v : I) : Set I := {u | ∃ g : G, N.ρ.act v g = u}

def pairAction : RightAction G (I × I) := N.ρ.prod N.ρ

def pairOrbit (p : I × I) : Set (I × I) := {q | ∃ g : G, (N.pairAction).act p g = q}

theorem mem_vertexOrbit_self (v : I) : v ∈ N.vertexOrbit v :=
  ⟨1, N.ρ.act_one v⟩

theorem vertexOrbit_nonempty (v : I) : Nonempty (N.vertexOrbit v) :=
  ⟨⟨v, N.mem_vertexOrbit_self v⟩⟩

theorem pairOrbit_card_le [Finite I] (p : I × I) :
    Nat.card (N.pairOrbit p) ≤ Nat.card (N.vertexOrbit p.1) * Nat.card (N.vertexOrbit p.2) := by
  let f : N.pairOrbit p → N.vertexOrbit p.1 × N.vertexOrbit p.2 := fun q =>
    (⟨q.val.1, let ⟨g, hg⟩ := q.property; ⟨g, congrArg Prod.fst hg⟩⟩,
     ⟨q.val.2, let ⟨g, hg⟩ := q.property; ⟨g, congrArg Prod.snd hg⟩⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨a1, b1⟩, _⟩ ⟨⟨a2, b2⟩, _⟩ h
    have h1 : a1 = a2 := congrArg (fun t => t.1.val) h
    have h2 : b1 = b2 := congrArg (fun t => t.2.val) h
    exact Subtype.ext (Prod.ext h1 h2)
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective f hf

def orient (v w : I) : I × I :=
  if Nat.card (N.vertexOrbit v) ≤ Nat.card (N.vertexOrbit w) then (v, w) else (w, v)

theorem orient_le (v w : I) :
    Nat.card (N.vertexOrbit (N.orient v w).1) ≤ Nat.card (N.vertexOrbit (N.orient v w).2) := by
  unfold orient
  split_ifs with h
  · exact h
  · exact Nat.le_of_not_ge h

theorem orient_nonuniform {n : ℕ} (D : N.Guide) (c : N.Coherent n) {v w : I}
    (h : ¬ D.Uniform n v w) :
    ¬ D.Uniform n (N.orient v w).1 (N.orient v w).2 := by
  unfold orient
  split_ifs with hle
  · exact h
  · exact D.reversed c h

theorem orient_pair_le_sq [Finite I] (v w : I) :
    Nat.card (N.pairOrbit (N.orient v w)) ≤
      Nat.card (N.vertexOrbit (N.orient v w).2) ^ 2 := by
  rw [pow_two]
  exact (N.pairOrbit_card_le _).trans (Nat.mul_le_mul_right _ (N.orient_le v w))

theorem arrival_nonempty {n : ℕ} (D : N.Guide) {v w : I} (h : ¬ D.Uniform n v w) :
    Nonempty (N.Arrival n v w) := by
  by_contra hne
  apply h
  intro a
  exact (hne ⟨a⟩).elim

theorem arrival_card_ge_two [Finite I] {n : ℕ} (D : N.Guide) {v w : I}
    (h : ¬ D.Uniform n v w) : 2 ≤ Nat.card (N.Arrival n v w) := by
  classical
  have hex : ∃ a b : N.Arrival n v w, a ≠ b := by
    by_contra! hall
    apply h
    intro a b
    rw [hall a b]
  obtain ⟨a, b, hab⟩ := hex
  let _ : Fintype (N.Arrival n v w) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hsub : ({a, b} : Finset (N.Arrival n v w)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({a, b} : Finset (N.Arrival n v w)).card = 2 := Finset.card_pair hab
  exact hcard ▸ Finset.card_le_card hsub

theorem arrival_card_le_deg [Finite I] {n : ℕ} {v w : I} (h : ¬ N.Reach n v w) :
    Nat.card (N.Arrival n v w) ≤ Nat.card {k : I // N.adj k w} := by
  let f : N.Arrival n v w → {k : I // N.adj k w} :=
    fun a => ⟨a.val, a.property.is_edge h⟩
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun t : {k : I // N.adj k w} => t.val) he)
  exact Nat.card_le_card_of_injective f hf

theorem deg_eq_of_act (i : I) (g : G) :
    Nat.card {k : I // N.adj k (N.ρ.act i g)} = Nat.card {k : I // N.adj k i} := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun k => ⟨N.ρ.act k.val g⁻¹, by
        simpa only [N.ρ.act_inv] using N.shift k.property g⁻¹⟩
      invFun := fun k => ⟨N.ρ.act k.val g, N.shift k.property g⟩
      left_inv := fun k => Subtype.ext (N.ρ.inv_act k.val g)
      right_inv := fun k => Subtype.ext (N.ρ.act_inv k.val g) }

theorem corner_finrank_act (i : I) (g : G) :
    finrank F (C (N.ρ.act i g)) = finrank F (C i) :=
  (N.M.pull (show N.ρ.act i g = _ from rfl)).toLinearEquiv.finrank_eq

theorem corner_finrank_walk {i j : I} (p : N.Walk i j) :
    finrank F (C i) = finrank F (C j) :=
  p.arc.map.toLinearEquiv.finrank_eq

end GenericOrbit

end Network

section ConcreteDimension

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    [Module.Finite F W] {P R : Family F G W} {V : Submodule F W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]

def edgeAddr {i j : Vertex P R} (e : vertexAdj P R x i j) : Address P R :=
  match i, j, e with
  | ⟨.left, f⟩, ⟨.right, c⟩, _ => (f, c)
  | ⟨.right, c⟩, ⟨.left, f⟩, _ => (f, c)

omit [Finite W] [Module.Finite F W] [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
theorem edgeAddr_ne_zero {i j : Vertex P R} (e : vertexAdj P R x i j) :
    cut P R (edgeAddr e) x ≠ 0 := by
  rcases i with ⟨_ | _, f⟩ <;> rcases j with ⟨_ | _, c⟩
  · exact False.elim e
  · exact e
  · exact e
  · exact False.elim e

omit [Finite W] in
theorem corner_le_piece (hV : Invariant P R V) (hx : x ∈ V)
    (full : Full P R x) {i j : Vertex P R} (e : vertexAdj P R x i j) :
    finrank F (Corner j.2) ≤ finrank F (piece P R V (edgeAddr e)) := by
  rcases i with ⟨_ | _, f⟩ <;> rcases j with ⟨_ | _, c⟩
  · exact False.elim e
  · let f' : Corner c →ₗ[F] piece P R V (c, f) :=
      (pre P R x (c, f)).codRestrict (piece P R V (c, f))
        (fun a => left_range P R x (c, f) hV hx ⟨a, rfl⟩)
    have hinj : Function.Injective f' := fun a b hab =>
      pre_injective full e (congrArg Subtype.val hab)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  · let f' : Corner c →ₗ[F] piece P R V (f, c) :=
      (post P R x (f, c)).codRestrict (piece P R V (f, c))
        (fun a => right_range P R x (f, c) hV hx ⟨a, rfl⟩)
    have hinj : Function.Injective f' := fun a b hab =>
      post_injective full e (congrArg Subtype.val hab)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  · exact False.elim e

theorem orbit_deg_finrank_le (hV : Invariant P R V) (hx : x ∈ V)
    (full : Full P R x) (w : Witnesses P R x y) (w₀ : Vertex P R) :
    Nat.card ((network full w).vertexOrbit w₀) *
      Nat.card {k // (network full w).adj k w₀} * finrank F (Corner w₀.2) ≤
      finrank F V := by
  let N := network full w
  let _ : Finite (Vertex P R) := finite_vertex P R
  let _ : Fintype (N.vertexOrbit w₀) := Fintype.ofFinite _
  let _ (j : N.vertexOrbit w₀) : Fintype {k // N.adj k j.val} := Fintype.ofFinite _
  let S := (j : N.vertexOrbit w₀) × {k // N.adj k j.val}
  let s : S → Address P R := fun t => edgeAddr t.2.property
  have hside (j : N.vertexOrbit w₀) : j.val.1 = w₀.1 := by
    obtain ⟨g, hg⟩ := j.property
    rw [← hg]
    rfl
  have hs : Function.Injective s := by
    rintro ⟨⟨⟨d1, c1⟩, hj1⟩, ⟨⟨dk1, ck1⟩, he1⟩⟩ ⟨⟨⟨d2, c2⟩, hj2⟩, ⟨⟨dk2, ck2⟩, he2⟩⟩ heq
    have hd : d1 = d2 := (hside ⟨⟨d1, c1⟩, hj1⟩).trans (hside ⟨⟨d2, c2⟩, hj2⟩).symm
    subst hd
    cases d1 <;> cases dk1 <;> cases dk2
    · exact False.elim he1
    · exact False.elim he1
    · exact False.elim he2
    · have hc : c1 = c2 := congrArg Prod.snd heq
      have hck : ck1 = ck2 := congrArg Prod.fst heq
      subst hc hck
      rfl
    · have hc : c1 = c2 := congrArg Prod.fst heq
      have hck : ck1 = ck2 := congrArg Prod.snd heq
      subst hc hck
      rfl
    · exact False.elim he2
    · exact False.elim he1
    · exact False.elim he1
  have hsum := rank_sum P R V s hs
  have hterm (t : S) : finrank F (Corner w₀.2) ≤ finrank F (piece P R V (s t)) := by
    obtain ⟨g, hg⟩ := t.1.property
    have hfr : finrank F (Corner t.1.val.2) = finrank F (Corner w₀.2) := by
      rw [← hg]
      exact N.corner_finrank_act w₀ g
    rw [← hfr]
    exact corner_le_piece hV hx full t.2.property
  have hlow : Fintype.card S * finrank F (Corner w₀.2) ≤
      ∑ t : S, finrank F (piece P R V (s t)) := by
    calc
      Fintype.card S * finrank F (Corner w₀.2)
          = ∑ _t : S, finrank F (Corner w₀.2) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ t : S, finrank F (piece P R V (s t)) :=
            Finset.sum_le_sum fun t _ => hterm t
  have hcardS : Fintype.card S =
      Nat.card (N.vertexOrbit w₀) * Nat.card {k // N.adj k w₀} := by
    rw [Fintype.card_sigma]
    have hdeg (j : N.vertexOrbit w₀) :
        Fintype.card {k // N.adj k j.val} = Nat.card {k // N.adj k w₀} := by
      obtain ⟨g, hg⟩ := j.property
      rw [← Nat.card_eq_fintype_card, ← hg]
      exact N.deg_eq_of_act w₀ g
    simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rw [hcardS] at hlow
  exact hlow.trans hsum

section NonuniformBounds

variable (hV : Invariant P R V) (hx : x ∈ V)
    (full : Full P R x) (w : Witnesses P R x y)
    {n : ℕ} (D : (network full w).Guide) (c : (network full w).Coherent n)
    {v w₀ : Vertex P R} (hne : ¬ D.Uniform n v w₀)
    (hle : Nat.card ((network full w).vertexOrbit v) ≤
      Nat.card ((network full w).vertexOrbit w₀))

include hne

omit [Module.Finite F W] in
theorem corner_finrank_eq :
    finrank F (Corner v.2) = finrank F (Corner w₀.2) := by
  obtain ⟨a⟩ := (network full w).arrival_nonempty D hne
  exact (network full w).corner_finrank_walk (D.walk a)

include hV hx c in
theorem option_finrank_orbit_le :
    Nat.card ((network full w).vertexOrbit w₀) *
      (Nat.card ((network full w).Arrival n v w₀) * finrank F (Corner v.2)) ≤
      finrank F V := by
  let _ : Finite (Vertex P R) := finite_vertex P R
  have hdist : ¬ (network full w).Reach n v w₀ := D.distant c hne
  have hdeg := (network full w).arrival_card_le_deg hdist
  have hmass := orbit_deg_finrank_le hV hx full w w₀
  rw [corner_finrank_eq full w D hne]
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdeg)).trans hmass

include hV hx c hle in
theorem pair_option_sq_le :
    Nat.card ((network full w).pairOrbit (v, w₀)) *
      (Nat.card ((network full w).Arrival n v w₀) * finrank F (Corner v.2)) ^ 2 ≤
      finrank F V ^ 2 := by
  let _ : Finite (Vertex P R) := finite_vertex P R
  let N := network full w
  have ht : Nat.card (N.pairOrbit (v, w₀)) ≤ Nat.card (N.vertexOrbit w₀) ^ 2 := by
    rw [pow_two]
    exact (N.pairOrbit_card_le (v, w₀)).trans (Nat.mul_le_mul_right _ hle)
  have hr := option_finrank_orbit_le hV hx full w D c hne
  calc
    Nat.card (N.pairOrbit (v, w₀)) *
        (Nat.card (N.Arrival n v w₀) * finrank F (Corner v.2)) ^ 2
        ≤ Nat.card (N.vertexOrbit w₀) ^ 2 *
          (Nat.card (N.Arrival n v w₀) * finrank F (Corner v.2)) ^ 2 :=
          Nat.mul_le_mul_right _ ht
    _ = (Nat.card (N.vertexOrbit w₀) *
          (Nat.card (N.Arrival n v w₀) * finrank F (Corner v.2))) ^ 2 := by
          rw [← mul_pow]
    _ ≤ finrank F V ^ 2 := Nat.pow_le_pow_left hr 2

omit [Module.Finite F W] in
theorem two_mul_corner_le_option :
    2 * finrank F (Corner v.2) ≤
      Nat.card ((network full w).Arrival n v w₀) * finrank F (Corner v.2) := by
  let _ : Finite (Vertex P R) := finite_vertex P R
  exact Nat.mul_le_mul_right _ ((network full w).arrival_card_ge_two D hne)

include hV hx c in
theorem option_le_finrank :
    Nat.card ((network full w).Arrival n v w₀) * finrank F (Corner v.2) ≤ finrank F V := by
  let _ : Finite (Vertex P R) := finite_vertex P R
  have hpos : 0 < Nat.card ((network full w).vertexOrbit w₀) := by
    have _ := (network full w).vertexOrbit_nonempty w₀
    exact Nat.card_pos
  exact (Nat.le_mul_of_pos_left _ hpos).trans (option_finrank_orbit_le hV hx full w D c hne)

include hV hx c hle in
theorem pair_corner_sq_le :
    Nat.card ((network full w).pairOrbit (v, w₀)) * finrank F (Corner v.2) ^ 2 ≤
      finrank F V ^ 2 := by
  let _ : Finite (Vertex P R) := finite_vertex P R
  have h1 : 1 ≤ Nat.card ((network full w).Arrival n v w₀) :=
    (by decide : 1 ≤ 2).trans ((network full w).arrival_card_ge_two D hne)
  have hle' : finrank F (Corner v.2) ≤
      Nat.card ((network full w).Arrival n v w₀) * finrank F (Corner v.2) :=
    Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle' 2)).trans
    (pair_option_sq_le hV hx full w D c hne hle)

include hV hx c in
theorem two_mul_corner_le_finrank :
    2 * finrank F (Corner v.2) ≤ finrank F V :=
  (two_mul_corner_le_option full w D hne).trans
    (option_le_finrank hV hx full w D c hne)

include hV hx c in
theorem arrival_card_le_finrank :
    Nat.card ((network full w).Arrival n v w₀) ≤ finrank F V := by
  have hd : 0 < finrank F (Corner v.2) := Module.finrank_pos
  exact (Nat.le_mul_of_pos_right _ hd).trans (option_le_finrank hV hx full w D c hne)

end NonuniformBounds

end ConcreteDimension

end GI.Auxiliary.SingleExponential.Operators.Paths
