module

public import GITheory.Group.Sift.Schreier

@[expose] public section

/-!
# Stabilizer chains, order and constructive membership

A certificate records the mathematical condition on each successive
transversal. The evaluator and order computation use only the resulting
lists. A direct construction with all Schreier generators establishes
correctness independently of the later list-size optimization.
-/

namespace GI.Sift

variable {G X : Type*} [Group G] (ρ : RightAction G X) [DecidableEq X] [Fintype X]

/-- Multiplication writes each element uniquely as a stabilizer element
times one of the stored representatives. -/
def stabilizerEquiv (x : X) (s : List G) :
    listGroup s ≃ (listGroup s ⊓ ρ.stabilizer x : Subgroup G) ×
      {r : G // r ∈ orbitReps ρ x s} where
  toFun g :=
    (⟨residual ρ x (orbitReps ρ x s) g, residual_inside ρ x s g.2⟩,
      ⟨representative ρ x (orbitReps ρ x s) g,
       representative_mem _ _ (orbitReps_one _ _ _) _⟩)
  invFun p :=
    ⟨p.1 * p.2, (listGroup s).mul_mem p.1.2.1 (orbitReps_inside _ _ _ _ p.2.2)⟩
  left_inv g := Subtype.ext (inv_mul_cancel_right _ _)
  right_inv := by
    rintro ⟨⟨a, ha, hx⟩, ⟨r, hr⟩⟩
    change ρ.act x a = x at hx
    have himg : ρ.act x (a * r) = ρ.act x r := by rw [ρ.act_mul, hx]
    have he : representative ρ x (orbitReps ρ x s) (a * r) = r := by
      apply List.inj_on_of_nodup_map (stages_nodup ρ x s (Fintype.card X))
        (representative_mem _ _ (orbitReps_one _ _ _) _) hr
      exact (representative_image ρ x ⟨r, hr, himg.symm⟩).trans himg
    apply Prod.ext
    · apply Subtype.ext
      change residual ρ x (orbitReps ρ x s) (a * r) = a
      rw [residual, he, mul_inv_cancel_right]
    · exact Subtype.ext he

theorem stabilizer_order (x : X) (s : List G) :
    Nat.card (listGroup s) =
      Nat.card (listGroup s ⊓ ρ.stabilizer x : Subgroup G) * (orbitReps ρ x s).length := by
  classical
  have hnodup : (orbitReps ρ x s).Nodup :=
    List.Nodup.of_map (ρ.act x) (stages_nodup _ _ _ _)
  have he : {r | r ∈ orbitReps ρ x s} = ((orbitReps ρ x s).toFinset : Set G) := by
    ext r
    simp
  rw [Nat.card_congr (stabilizerEquiv ρ x s), Nat.card_prod]
  congr 1
  exact (Nat.card_coe_set_eq {r | r ∈ orbitReps ρ x s}).trans
    (by rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup])

/-- A level specifies the base point and one representative per orbit
image. A chain is stored in decreasing subgroup order. -/
abbrev Chain (G X : Type*) := List (X × List G)

/-- At each step *any* generating list for the subgroup may be used. -/
inductive Certified : Subgroup G → Chain G X → Prop
  | nil : Certified ⊥ []
  | cons (x : X) (s : List G) {tail : Chain G X}
      (child : Certified (listGroup s ⊓ ρ.stabilizer x) tail) :
      Certified (listGroup s) ((x, orbitReps ρ x s) :: tail)

/-- Sift down the chain by multiplying by inverse representatives. -/
def sift : Chain G X → G → G
  | [], g => g
  | (x, R) :: tail, g => sift tail (residual ρ x R g)

/-- The order is the product of orbit lengths. -/
def order {G X : Type*} : Chain G X → ℕ
  | [] => 1
  | (_, R) :: tail => order tail * R.length

variable {ρ} {K : Subgroup G} {chain : Chain G X}

theorem Certified.sift_iff (h : Certified ρ K chain) (g : G) : sift ρ chain g = 1 ↔ g ∈ K := by
  induction h generalizing g with
  | nil => exact Subgroup.mem_bot.symm
  | cons x s child ih =>
    rw [sift, ih, ← stabilizerList_correct]
    exact (sift_step_iff ρ x s g).symm

theorem Certified.order_eq (h : Certified ρ K chain) : order chain = Nat.card K := by
  induction h with
  | nil => exact Subgroup.card_bot.symm
  | cons x s child ih =>
    rw [order, ih, ← stabilizer_order]

/-- A successful test also gives an explicit factorization into transversal
elements. The list is in multiplication order, deepest level first. -/
def factors (ρ : RightAction G X) : Chain G X → G → List G
  | [], _ => []
  | (x, R) :: tail, g =>
    factors ρ tail (residual ρ x R g) ++ [representative ρ x R g]

omit [Fintype X] in
theorem factors_spec (ρ : RightAction G X) (t : Chain G X) (g : G) :
    sift ρ t g * (factors ρ t g).prod = g := by
  induction t generalizing g with
  | nil => simp [sift, factors]
  | cons p tail ih =>
    obtain ⟨x, R⟩ := p
    rw [sift, factors, List.prod_append, List.prod_singleton, ← mul_assoc, ih]
    exact inv_mul_cancel_right _ _

theorem Certified.factorization (h : Certified ρ K chain) {g : G} (hg : g ∈ K) :
    (factors ρ chain g).prod = g := by
  simpa [(h.sift_iff g).mpr hg] using factors_spec ρ chain g

variable (ρ)

/-- Terminal pointwise stabilizer list for a prefix of the base. -/
def pointwise : List X → List G → List G
  | [], s => s
  | x :: xs, s => pointwise xs (stabilizerList ρ x s)

theorem pointwise_iff (xs : List X) (s : List G) (g : G) :
    g ∈ listGroup (pointwise ρ xs s) ↔ g ∈ listGroup s ∧ ∀ x ∈ xs, ρ.act x g = x := by
  induction xs generalizing s with
  | nil => simp [pointwise]
  | cons x xs ih =>
    rw [pointwise, ih, stabilizerList_correct, Subgroup.mem_inf, RightAction.mem_stabilizer,
      List.forall_mem_cons, and_assoc]

/-- A base separates the identity from all other group elements. -/
def IsBase (xs : List X) (K : Subgroup G) : Prop :=
  ∀ g ∈ K, (∀ x ∈ xs, ρ.act x g = x) → g = 1

omit [Fintype X] [DecidableEq X] in
theorem isBase_of_faithful (hρ : Function.Injective ρ.toPerm) (xs : List X)
    (hx : ∀ x, x ∈ xs) (K : Subgroup G) : IsBase ρ xs K := by
  intro g _ hg
  apply hρ
  rw [← inv_inj, map_one, inv_one]
  ext x
  rw [ρ.inv_toPerm_apply, hg _ (hx x), Equiv.Perm.one_apply]

/-- Direct construction. This version may expand the Schreier lists before
compressing, so no polynomial size bound is inferred for its working lists. -/
def build : List X → List G → Chain G X
  | [], _ => []
  | x :: xs, s => (x, orbitReps ρ x s) :: build xs (stabilizerList ρ x s)

theorem build_correct (xs : List X) (s : List G) (h : IsBase ρ xs (listGroup s)) :
    Certified ρ (listGroup s) (build ρ xs s) := by
  induction xs generalizing s with
  | nil =>
    have hbot : listGroup s = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).mpr fun g hg => h g hg (by simp)
    rw [build, hbot]
    exact .nil
  | cons x xs ih =>
    rw [build]
    apply Certified.cons
    rw [← stabilizerList_correct]
    apply ih
    intro g hg hfix
    rw [stabilizerList_correct] at hg
    exact h g hg.1 (List.forall_mem_cons.mpr ⟨hg.2, hfix⟩)

/-- Storage for the *final* transversal lists is quadratic for a base
listing all points without repetition. -/
theorem build_size (xs : List X) (s : List G) :
    ((build ρ xs s).map fun p => p.2.length).sum ≤ xs.length * Fintype.card X := by
  induction xs generalizing s with
  | nil => simp [build]
  | cons x xs ih =>
    rw [build, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih _) (orbitReps_length _ _ _)

variable [DecidableEq G]

def member (xs : List X) (s : List G) (g : G) : Bool := decide (sift ρ (build ρ xs s) g = 1)

theorem member_correct (hρ : Function.Injective ρ.toPerm) (xs : List X) (hx : ∀ x, x ∈ xs) :
    MembershipSpec (member ρ xs) := by
  intro s g
  exact decide_eq_true_iff.trans ((build_correct ρ xs s
    (isBase_of_faithful ρ hρ xs hx _)).sift_iff g)

/-- Executable compression given the finite action and its point list. -/
def compress (xs : List X) (s : List G) : List G := compressWith (member ρ xs) s

theorem compress_correct (hρ : Function.Injective ρ.toPerm) (xs : List X)
    (hx : ∀ x, x ∈ xs) (s : List G) :
    listGroup (compress ρ xs s) = listGroup s ∧
      (compress ρ xs s).length ≤ Nat.card X * Nat.card X := by
  have : Finite G := Finite.of_injective ρ.toPerm hρ
  have hm := member_correct ρ hρ xs hx
  exact ⟨listGroup_compressWith hm s, compressWith_length ρ.toPerm hρ hm s⟩

end GI.Sift
