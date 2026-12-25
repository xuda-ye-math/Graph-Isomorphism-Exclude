module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Dimension
public import GITheory.Auxiliary.SingleExponential.Components.Demand

@[expose] public section

/-!
# Pair-orbit equations, equalizer subalgebras, and leaf demands

At a non-uniform pair `(v, w)`, requiring a single pair of endpoint units
`(a, b)` to match across all arrivals `l : Arrival n v w` defines a
compatible table on the pair orbit. The equalizer of the arrival algebra
identifications is a proper unital subalgebra at the first endpoint. When
the pair-orbit table is full, the witness units conjugate these equalizers
and yield a genuine `Demand` on the first-endpoint side.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Ideals Aggregate Module GI.Sift

namespace Network
namespace Guide

section EqualizerGeneric

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {N : Network F G I C} {n : ℕ} (D : N.Guide)

def equalizer (n : ℕ) (v w : I) : Subalgebra F (C v) where
  carrier := {a | ∀ l l' : N.Arrival n v w, (D.arc l).map a = (D.arc l').map a}
  mul_mem' {a b} ha hb l l' := by rw [map_mul, map_mul, ha l l', hb l l']
  one_mem' l l' := by rw [map_one, map_one]
  add_mem' {a b} ha hb l l' := by rw [map_add, map_add, ha l l', hb l l']
  zero_mem' l l' := by rw [map_zero, map_zero]
  algebraMap_mem' r l l' := by rw [AlgEquiv.commutes, AlgEquiv.commutes]

theorem equalizer_ne_top {v w : I} (h : ¬ D.Uniform n v w) :
    D.equalizer n v w ≠ ⊤ := by
  intro htop
  apply h
  intro l l'
  ext a
  exact (show a ∈ D.equalizer n v w from htop ▸ Algebra.mem_top) l l'

def PairPass (n : ℕ) (v w : I) (t : Bool) (g : G) (a : (C v)ˣ) (b : (C w)ˣ) : Prop :=
  ∀ l : N.Arrival n v w, (D.arc l).out t g a = b

def PairLeft (n : ℕ) (v w : I) (t : Bool) (g : G) (a : (C v)ˣ) : Prop :=
  ∃ b : (C w)ˣ, D.PairPass n v w t g a b

def pairSolutions (n : ℕ) (v w : I) (t : Bool) : Set G :=
  {g | ∃ a b, D.PairPass n v w t g a b}

def pairTable (n : ℕ) : Table G (I × I) :=
  fun p q => {g | N.pairAction.act p g = q ∧ g ∈ D.pairSolutions n p.1 p.2 true}

theorem pairPass_one (v w : I) :
    D.PairPass n v w false 1 (N.M.unit v) (N.M.unit w) :=
  fun l => D.one l

theorem pairPass_of_satisfies {t : Bool} {g : G} {u : ∀ i, (C i)ˣ}
    (h : N.Satisfies t g u) (v w : I) :
    D.PairPass n v w t g (u v) (u w) :=
  fun l => (D.walk l).pass h

theorem solutions_subset_pairTable (t : I × I → Prop) :
    N.solutions true ⊆ {g | ∀ p, t p → g ∈ D.pairTable n p (N.pairAction.act p g)} := by
  rintro g ⟨u, hu⟩ p _
  exact ⟨rfl, u p.1, u p.2, D.pairPass_of_satisfies hu p.1 p.2⟩

theorem pairPass_ratio {v w : I} {t : Bool} {g : G} {a a' : (C v)ˣ} {b b' : (C w)ˣ}
    (h1 : D.PairPass n v w t g a b) (h2 : D.PairPass n v w t g a' b') :
    (a * a'⁻¹).val ∈ D.equalizer n v w := by
  intro l l'
  have eq1 (u : N.Arrival n v w) :
      Arc.unitMap (D.arc u).map (a * a'⁻¹) = b * b'⁻¹ := by
    have e1 := h1 u
    have e2 := h2 u
    rw [Arc.out] at e1 e2
    rw [map_mul, map_inv]
    calc
      Arc.unitMap (D.arc u).map a * (Arc.unitMap (D.arc u).map a')⁻¹
          = (Arc.unitMap (D.arc u).map a * (D.arc u).cost t g) *
            (Arc.unitMap (D.arc u).map a' * (D.arc u).cost t g)⁻¹ := by
            simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      _ = b * b'⁻¹ := by rw [e1, e2]
  exact congrArg Units.val ((eq1 l).trans (eq1 l').symm)

theorem pairLeft_iff {v w : I} {t : Bool} {g : G} {a₀ : (C v)ˣ} {b₀ : (C w)ˣ}
    (hne : Nonempty (N.Arrival n v w)) (h0 : D.PairPass n v w t g a₀ b₀) (a : (C v)ˣ) :
    D.PairLeft n v w t g a ↔ (a * a₀⁻¹).val ∈ D.equalizer n v w := by
  constructor
  · rintro ⟨b, hb⟩
    exact D.pairPass_ratio hb h0
  · intro hmem
    obtain ⟨l₀⟩ := hne
    refine ⟨Arc.unitMap (D.arc l₀).map (a * a₀⁻¹) * b₀, fun l => ?_⟩
    have heq : Arc.unitMap (D.arc l).map (a * a₀⁻¹) = Arc.unitMap (D.arc l₀).map (a * a₀⁻¹) :=
      Units.ext (hmem l l₀)
    calc
      (D.arc l).out t g a = (D.arc l).out t g ((a * a₀⁻¹) * a₀) := by rw [inv_mul_cancel_right]
      _ = Arc.unitMap (D.arc l).map (a * a₀⁻¹) * (D.arc l).out t g a₀ := by
        rw [Arc.out, map_mul, mul_assoc, ← Arc.out]
      _ = Arc.unitMap (D.arc l₀).map (a * a₀⁻¹) * b₀ := by rw [h0 l, heq]

variable (c : N.Coherent n)
include c

theorem pairPass_mul {v w v' w' v'' w'' : I} {t : Bool} {g h : G}
    (pv : N.ρ.act v g = v') (pw : N.ρ.act w g = w')
    (pv' : N.ρ.act v' h = v'') (pw' : N.ρ.act w' h = w'')
    {a : (C v)ˣ} {b : (C w)ˣ} {a' : (C v')ˣ} {b' : (C w')ˣ}
    (h1 : D.PairPass n v w false g a b) (h2 : D.PairPass n v' w' t h a' b') :
    D.PairPass n v w t (g * h) (N.M.mul pv pv' a a') (N.M.mul pw pw' b b') := by
  intro l
  have e := (D.move c l pv pw).times t h a a'
  rw [h1 l, h2 (l.move pv pw)] at e
  have hml : (Step.fromMotion N.M pv).mul h a a' = N.M.mul pv pv' a a' := by
    subst pv'
    rfl
  have hmr : (Step.fromMotion N.M pw).mul h b b' = N.M.mul pw pw' b b' := by
    subst pw'
    rfl
  rw [hml, hmr] at e
  exact e

theorem pairPass_left_quotient {v w v' w' qv qw : I} {t : Bool} {g h : G}
    (pv : N.ρ.act v g = qv) (pw : N.ρ.act w g = qw)
    (pv' : N.ρ.act v' h = qv) (pw' : N.ρ.act w' h = qw)
    {a₁ : (C v)ˣ} {b₁ : (C w)ˣ} {a₂ : (C v')ˣ} {b₂ : (C w')ˣ}
    (h1 : D.PairPass n v w t g a₁ b₁) (h2 : D.PairPass n v' w' t h a₂ b₂) :
    ∃ a₀ b₀, D.PairPass n v w false (g * h⁻¹) a₀ b₀ := by
  have p0v : N.ρ.act v (g * h⁻¹) = v' := by
    rw [N.ρ.act_mul, pv, (N.ρ.act_eq_iff v' qv h).mp pv']
  have p0w : N.ρ.act w (g * h⁻¹) = w' := by
    rw [N.ρ.act_mul, pw, (N.ρ.act_eq_iff w' qw h).mp pw']
  let a₀ : (C v)ˣ := a₁ * (N.M.twist p0v pv')⁻¹ * (N.M.send p0v a₂)⁻¹
  let b₀ : (C w)ˣ := b₁ * (N.M.twist p0w pw')⁻¹ * (N.M.send p0w b₂)⁻¹
  have ha : N.M.mul p0v pv' a₀ a₂ = a₁ := by
    simp only [Motion.mul, a₀, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc, inv_mul_cancel_right]
  have hb : N.M.mul p0w pw' b₀ b₂ = b₁ := by
    simp only [Motion.mul, b₀, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc, inv_mul_cancel_right]
  refine ⟨a₀, b₀, fun l => ?_⟩
  have e := (D.move c l p0v p0w).times t h a₀ a₂
  rw [inv_mul_cancel_right, h2 (l.move p0v p0w)] at e
  have hml : (Step.fromMotion N.M p0v).mul h a₀ a₂ = N.M.mul p0v pv' a₀ a₂ := by
    subst pv'
    rfl
  have hmr : (Step.fromMotion N.M p0w).mul h ((D.arc l).out false (g * h⁻¹) a₀) b₂ =
      N.M.mul p0w pw' ((D.arc l).out false (g * h⁻¹) a₀) b₂ := by
    subst pw'
    rfl
  rw [hml, ha, h1 l, ← hb, hmr] at e
  exact (N.M.cancel_right p0w pw' b₂ e).symm

theorem pairTable_compatible : Compatible N.pairAction (D.pairTable n) where
  moves _ _ _ h := h.1
  ternary := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ ⟨qv, qw⟩ ⟨qv', qw'⟩ g h k ⟨hg, a₁, b₁, h1⟩ ⟨hh, a₂, b₂, h2⟩
      ⟨hk, a₃, b₃, h3⟩
    have pv : N.ρ.act v g = qv := congrArg Prod.fst hg
    have pw : N.ρ.act w g = qw := congrArg Prod.snd hg
    have pv' : N.ρ.act v' h = qv := congrArg Prod.fst hh
    have pw' : N.ρ.act w' h = qw := congrArg Prod.snd hh
    have pkv' : N.ρ.act v' k = qv' := congrArg Prod.fst hk
    have pkw' : N.ρ.act w' k = qw' := congrArg Prod.snd hk
    have p0v : N.ρ.act v (g * h⁻¹) = v' := by
      rw [N.ρ.act_mul, pv, (N.ρ.act_eq_iff v' qv h).mp pv']
    have p0w : N.ρ.act w (g * h⁻¹) = w' := by
      rw [N.ρ.act_mul, pw, (N.ρ.act_eq_iff w' qw h).mp pw']
    obtain ⟨a₀, b₀, h0⟩ := D.pairPass_left_quotient c pv pw pv' pw' h1 h2
    refine ⟨?_, _, _, D.pairPass_mul c p0v p0w pkv' pkw' h0 h3⟩
    exact Prod.ext (show N.ρ.act v (g * h⁻¹ * k) = qv' by rw [N.ρ.act_mul, p0v, pkv'])
      (show N.ρ.act w (g * h⁻¹ * k) = qw' by rw [N.ρ.act_mul, p0w, pkw'])

theorem pairPass_normal {v w v' w' : I} {g : G}
    (pv : N.ρ.act v g = v') (pw : N.ρ.act w g = w')
    {a : (C v)ˣ} {b : (C w)ˣ} (h : D.PairPass n v w false g a b) (x : C v') :
    x ∈ D.equalizer n v' w' ↔ a.val * N.M.pull pv x * (a⁻¹).val ∈ D.equalizer n v w := by
  have hconj (l : N.Arrival n v w) :
      (D.arc l).map (a.val * N.M.pull pv x * (a⁻¹).val) =
        b.val * N.M.pull pw ((D.arc (l.move pv pw)).map x) * (b⁻¹).val := by
    have hnat := (D.move c l pv pw).natural x
    dsimp only [Step.fromMotion] at hnat
    have hout : (D.arc l).map a.val * ((D.arc l).cost false g).val = b.val :=
      congrArg Units.val (h l)
    have hmul : (D.arc l).map (a.val * N.M.pull pv x * (a⁻¹).val) * b.val =
        b.val * N.M.pull pw ((D.arc (l.move pv pw)).map x) := by
      calc
        (D.arc l).map (a.val * N.M.pull pv x * (a⁻¹).val) * b.val
            = (D.arc l).map a.val * (D.arc l).map (N.M.pull pv x) *
                (((D.arc l).map (a⁻¹).val * (D.arc l).map a.val) * ((D.arc l).cost false g).val) := by
              rw [← hout, map_mul, map_mul]
              simp only [mul_assoc]
        _ = (D.arc l).map a.val * ((D.arc l).map (N.M.pull pv x) * ((D.arc l).cost false g).val) := by
              rw [← map_mul (D.arc l).map (a⁻¹).val a.val, Units.inv_mul, map_one, one_mul, mul_assoc]
        _ = ((D.arc l).map a.val * ((D.arc l).cost false g).val) *
              N.M.pull pw ((D.arc (l.move pv pw)).map x) := by
              rw [hnat, ← mul_assoc]
        _ = b.val * N.M.pull pw ((D.arc (l.move pv pw)).map x) := by rw [hout]
    have hdiv := congrArg (· * (b⁻¹).val) hmul
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hdiv
  let hbij := Arrival.bijection (N := N) (n := n) pv pw
  constructor
  · intro hx l₁ l₂
    rw [hconj l₁, hconj l₂, hx (l₁.move pv pw) (l₂.move pv pw)]
  · intro hx l₁' l₂'
    obtain ⟨l₁, rfl⟩ := hbij.surjective l₁'
    obtain ⟨l₂, rfl⟩ := hbij.surjective l₂'
    have heq := hx l₁ l₂
    rw [hconj l₁, hconj l₂] at heq
    have h1 := congrArg (fun z => (b⁻¹).val * z * b.val) heq
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] at h1
    exact (N.M.pull pw).injective h1

theorem pairPass_nonuniform {v w v' w' : I} {g : G}
    (pv : N.ρ.act v g = v') (pw : N.ρ.act w g = w')
    {a : (C v)ˣ} {b : (C w)ˣ} (h : D.PairPass n v w false g a b)
    (hne : ¬ D.Uniform n v w) : ¬ D.Uniform n v' w' := by
  intro hunif
  apply D.equalizer_ne_top hne
  apply top_unique
  intro y _
  let x : C v' := (N.M.pull pv).symm ((a⁻¹).val * y * a.val)
  have hx : x ∈ D.equalizer n v' w' := fun l l' => by rw [hunif l l']
  have hy := (D.pairPass_normal c pv pw h x).mp hx
  have heq : a.val * N.M.pull pv x * (a⁻¹).val = y := by
    simp only [x, AlgEquiv.apply_symm_apply]
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  rwa [heq] at hy

theorem pairTable_full_iff {t : ℕ} (action : RightAction G (Fin t))
    (pos : Fin t → I × I) (heq : ∀ i g, N.pairAction.act (pos i) g = pos (action.act i g))
    (l : List G) (hl : listGroup l = ⊤) :
    Matches action (fun i j => D.pairTable n (pos i) (pos j)) = Set.univ ↔
      (∀ i, 1 ∈ D.pairSolutions n (pos i).1 (pos i).2 true) ∧
      ∀ g ∈ l, ∀ i, g ∈ D.pairSolutions n (pos i).1 (pos i).2 false := by
  constructor
  · intro hfull
    have hall (g : G) (i : Fin t) :
        g ∈ D.pairSolutions n (pos i).1 (pos i).2 true :=
      ((show g ∈ Matches action (fun i j => D.pairTable n (pos i) (pos j)) from
        hfull.symm ▸ Set.mem_univ g) i).2
    refine ⟨fun i => hall 1 i, fun g _ i => ?_⟩
    obtain ⟨a₁, b₁, h1⟩ := hall g i
    obtain ⟨a₂, b₂, h2⟩ := hall 1 (action.act i g)
    have hact := heq i g
    have pv : N.ρ.act (pos i).1 g = (pos (action.act i g)).1 := congrArg Prod.fst hact
    have pw : N.ρ.act (pos i).2 g = (pos (action.act i g)).2 := congrArg Prod.snd hact
    have hq := D.pairPass_left_quotient c pv pw (N.ρ.act_one _) (N.ρ.act_one _) h1 h2
    change ∃ a₀ b₀, D.PairPass n (pos i).1 (pos i).2 false g a₀ b₀
    simpa only [inv_one, mul_one] using hq
  · rintro ⟨htgt, hsrc⟩
    let S : Subgroup G :=
      { carrier := {g | ∀ i, g ∈ D.pairSolutions n (pos i).1 (pos i).2 false}
        one_mem' := fun i => ⟨N.M.unit _, N.M.unit _, D.pairPass_one _ _⟩
        mul_mem' := by
          intro g h hg hh i
          obtain ⟨a₁, b₁, h1⟩ := hg i
          obtain ⟨a₂, b₂, h2⟩ := hh (action.act i g)
          have hact := heq i g
          have hact' := heq (action.act i g) h
          exact ⟨_, _, D.pairPass_mul c (congrArg Prod.fst hact) (congrArg Prod.snd hact)
            (congrArg Prod.fst hact') (congrArg Prod.snd hact') h1 h2⟩
        inv_mem' := by
          intro g hg i
          obtain ⟨a₂, b₂, h2⟩ := hg (action.act i g⁻¹)
          have hact := heq (action.act i g⁻¹) g
          rw [action.inv_act] at hact
          have hq := D.pairPass_left_quotient c (N.ρ.act_one _) (N.ρ.act_one _)
            (congrArg Prod.fst hact) (congrArg Prod.snd hact) (D.pairPass_one _ _) h2
          change ∃ a₀ b₀, D.PairPass n (pos i).1 (pos i).2 false g⁻¹ a₀ b₀
          simpa only [one_mul] using hq }
    have htop : S = ⊤ := by
      have hle : listGroup l ≤ S := (Subgroup.closure_le S).mpr fun g hg => hsrc g hg
      rw [hl] at hle
      exact top_unique hle
    apply Set.eq_univ_of_forall
    intro g i
    have hsg : g ∈ S := htop ▸ Subgroup.mem_top g
    obtain ⟨a₁, b₁, h1⟩ := hsg i
    obtain ⟨a₂, b₂, h2⟩ := htgt (action.act i g)
    have hact := heq i g
    have hmul := D.pairPass_mul c (congrArg Prod.fst hact) (congrArg Prod.snd hact)
      (N.ρ.act_one _) (N.ρ.act_one _) h1 h2
    rw [mul_one] at hmul
    exact ⟨hact, _, _, hmul⟩

end EqualizerGeneric

end Guide
end Network

section ConcreteDemand

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]

theorem sigma_cast {α : Type*} {β : α → Type*} {x : (a : α) × β a} {a : α}
    (h : x.1 = a) : x = ⟨a, h ▸ x.2⟩ := by
  rcases x with ⟨a', b⟩
  cases h
  rfl

def pairDemand (full : Full P R x) (w : Witnesses P R x y)
    {n : ℕ} (D : (network full w).Guide) (c : (network full w).Coherent n)
    {t : ℕ} (ht : 0 < t) (action : RightAction G (Fin t))
    (trans : ∀ i j, ∃ g, action.act i g = j)
    (d : Hand) (pos : Fin t → Vertex P R × Vertex P R)
    (hside : ∀ i, (pos i).1.1 = d)
    (heq : ∀ i g, (network full w).pairAction.act (pos i) g = pos (action.act i g))
    (i₀ : Fin t) (hne : ¬ D.Uniform n (pos i₀).1 (pos i₀).2)
    (hfull : Matches action (fun i j => D.pairTable n (pos i) (pos j)) = Set.univ) :
    Demand P R x y d := by
  let N := network full w
  have hmem_true (g : G) (i : Fin t) :
      g ∈ D.pairSolutions n (pos i).1 (pos i).2 true :=
    ((show g ∈ Matches action (fun i j => D.pairTable n (pos i) (pos j)) from
      hfull.symm ▸ Set.mem_univ g) i).2
  have hmem_false (g : G) (i : Fin t) :
      g ∈ D.pairSolutions n (pos i).1 (pos i).2 false := by
    obtain ⟨a₁, b₁, h1⟩ := hmem_true g i
    obtain ⟨a₂, b₂, h2⟩ := hmem_true 1 (action.act i g)
    have hact := heq i g
    have hq := D.pairPass_left_quotient c (congrArg Prod.fst hact) (congrArg Prod.snd hact)
      (N.ρ.act_one _) (N.ρ.act_one _) h1 h2
    change ∃ a₀ b₀, D.PairPass n (pos i).1 (pos i).2 false g a₀ b₀
    simpa only [inv_one, mul_one] using hq
  let cCenter : Fin t → (vertex P R d).Center := fun i => (hside i) ▸ (pos i).1.2
  have hpos_eq (i : Fin t) : (pos i).1 = ⟨d, cCenter i⟩ := sigma_cast (hside i)
  have hequiv (i : Fin t) (g : G) :
      cCenter (action.act i g) = (vertex P R d).labels.act (cCenter i) g := by
    have hact : N.ρ.act (pos i).1 g = (pos (action.act i g)).1 := congrArg Prod.fst (heq i g)
    rw [hpos_eq i, hpos_eq (action.act i g)] at hact
    exact (eq_of_heq (Sigma.mk.inj hact).2).symm
  have hpair_src (i : Fin t) (g : G) :
      ∃ a : (Corner (cCenter i))ˣ, ∃ b : (Corner (pos i).2.2)ˣ,
        D.PairPass n ⟨d, cCenter i⟩ (pos i).2 false g a b := by
    have := hmem_false g i
    rwa [hpos_eq i] at this
  have hpair_tgt (i : Fin t) :
      ∃ a : (Corner (cCenter i))ˣ, ∃ b : (Corner (pos i).2.2)ˣ,
        D.PairPass n ⟨d, cCenter i⟩ (pos i).2 true 1 a b := by
    have := hmem_true 1 i
    rwa [hpos_eq i] at this
  choose U Ub hU using hpair_src
  choose V Vb hV using hpair_tgt
  have hne_all (i : Fin t) : ¬ D.Uniform n ⟨d, cCenter i⟩ (pos i).2 := by
    obtain ⟨g, hg⟩ := trans i₀ i
    obtain ⟨a, b, hab⟩ := hmem_false g i₀
    have hact := heq i₀ g
    rw [hg] at hact
    have hres := D.pairPass_nonuniform c (congrArg Prod.fst hact) (congrArg Prod.snd hact) hab hne
    rwa [hpos_eq i] at hres
  have harrive_nonempty (i : Fin t) : Nonempty (N.Arrival n ⟨d, cCenter i⟩ (pos i).2) :=
    N.arrival_nonempty D (hne_all i)
  let rules : Operators.Leaves (vertex P R d).motion action cCenter := {
    equivariance := hequiv
    K := fun i => D.equalizer n ⟨d, cCenter i⟩ (pos i).2
    proper := fun i => D.equalizer_ne_top (hne_all i)
    U := U
    V := V
    identity := fun i => D.pairPass_ratio (D.pairPass_one ⟨d, cCenter i⟩ (pos i).2) (hU i 1)
    product := fun i g h => by
      have hact := heq i g
      have hact' := heq (action.act i g) h
      have pv : N.ρ.act ⟨d, cCenter i⟩ g = ⟨d, cCenter (action.act i g)⟩ := by
        rw [← hpos_eq i, ← hpos_eq (action.act i g)]
        exact congrArg Prod.fst hact
      have pv' : N.ρ.act ⟨d, cCenter (action.act i g)⟩ h =
          ⟨d, cCenter (action.act (action.act i g) h)⟩ := by
        rw [← hpos_eq (action.act i g), ← hpos_eq (action.act (action.act i g) h)]
        exact congrArg Prod.fst hact'
      have hmul := D.pairPass_mul c pv (congrArg Prod.snd hact) pv' (congrArg Prod.snd hact')
        (hU i g) (hU (action.act i g) h)
      exact D.pairPass_ratio hmul (hU i (g * h))
    normal := fun i g a => by
      have hact := heq i g
      have pv : N.ρ.act ⟨d, cCenter i⟩ g = ⟨d, cCenter (action.act i g)⟩ := by
        rw [← hpos_eq i, ← hpos_eq (action.act i g)]
        exact congrArg Prod.fst hact
      exact D.pairPass_normal c pv (congrArg Prod.snd hact) (hU i g) a }
  refine
    { n := t
      pos := ht
      action := action
      trans := trans
      c := cCenter
      rules := rules
      source := fun {g p r} h i => by
        have hsat := (pass_iff full w false g h.right h.left).mp h
        have hp := D.pairPass_of_satisfies (n := n) hsat ⟨d, cCenter i⟩ (pos i).2
        have hcorr : corrections h.right h.left ⟨d, cCenter i⟩ =
            (vertex P R d).correction (cCenter i) (allowed d h) :=
          corrections_eq h ⟨d, cCenter i⟩
        change ((vertex P R d).correction (cCenter i) (allowed d h) * (U i g)⁻¹).val ∈
          D.equalizer n ⟨d, cCenter i⟩ (pos i).2
        rw [← hcorr]
        exact D.pairPass_ratio hp (hU i g)
      target := fun {g p r} h i => by
        rw [Operators.Leaves.target_iff]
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
          (N.ρ.act_one _) (N.ρ.act_one _) (hU i g) (hV (action.act i g))
        rw [mul_one] at hmul
        change ((vertex P R d).correction (cCenter i) (allowed d h) *
            ((vertex P R d).motion.mul (rules.step i g) ((vertex P R d).labels.act_one _)
              (U i g) (V (action.act i g)))⁻¹).val ∈
          D.equalizer n ⟨d, cCenter i⟩ (pos i).2
        rw [← hcorr]
        exact D.pairPass_ratio hp hmul }

end ConcreteDemand

end GI.Auxiliary.SingleExponential.Operators.Paths
