module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Test
public import GITheory.Group.Abelian.Permutation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

/-!
# Central ratios when all option algebra maps agree

When every arrival at the same endpoints shares the same algebra
identification, the ratio of two source weights lies in the center and
satisfies a genuine 1-cocycle law. A non-central target ratio immediately
rejects. Otherwise the action on option-pair triples is a genuine group
action whose marked-set transporter is necessary, non-full at a failed
test, and has orbit size bounded by `2 ^ (2 * |X|)` times the number of
option pairs.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

namespace Network

open GI.Sift

section CenterHelpers

variable {F A B : Type} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]

theorem unit_inv_mem_center {u : Aˣ} (hu : u.val ∈ Subalgebra.center F A) :
    (u⁻¹).val ∈ Subalgebra.center F A := by
  rw [Subalgebra.mem_center_iff] at hu ⊢
  intro x
  have h := congrArg (fun z => (u⁻¹).val * z * (u⁻¹).val) (hu x)
  simpa only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] using h.symm

def toCenterUnit (u : Aˣ) (hu : u.val ∈ Subalgebra.center F A) :
    (Subalgebra.center F A)ˣ where
  val := ⟨u.val, hu⟩
  inv := ⟨(u⁻¹).val, unit_inv_mem_center hu⟩
  val_inv := Subtype.ext u.val_inv
  inv_val := Subtype.ext u.inv_val

@[simp] theorem toCenterUnit_val (u : Aˣ) (hu : u.val ∈ Subalgebra.center F A) :
    ((toCenterUnit u hu).val : Subalgebra.center F A).val = u.val := rfl

theorem algEquiv_mem_center (e : A ≃ₐ[F] B) {x : A} :
    e x ∈ Subalgebra.center F B ↔ x ∈ Subalgebra.center F A := by
  simp only [Subalgebra.mem_center_iff]
  constructor
  · intro h y
    apply e.injective
    rw [map_mul, map_mul, h (e y)]
  · intro h y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, h z]

def restrictCenter (e : A ≃ₐ[F] B) :
    Subalgebra.center F A ≃ₐ[F] Subalgebra.center F B where
  toFun x := ⟨e x.val, (algEquiv_mem_center e).mpr x.property⟩
  invFun y := ⟨e.symm y.val, (algEquiv_mem_center e.symm).mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  commutes' r := Subtype.ext (e.commutes r)

@[simp] theorem restrictCenter_val (e : A ≃ₐ[F] B) (x : Subalgebra.center F A) :
    (restrictCenter e x).val = e x.val := rfl

theorem center_algEquiv_comm [IsSimpleRing A] [Finite A] :
    IsMulCommutative (Subalgebra.center F A ≃ₐ[F] Subalgebra.center F A) := by
  have hf : IsField (Subalgebra.center F A) := by
    refine ⟨⟨0, 1, zero_ne_one⟩, fun x y => Subtype.ext (Subalgebra.mem_center_iff.mp y.property x.val), ?_⟩
    intro x hx
    have hxn : x.val ≠ 0 := fun e => hx (Subtype.ext e)
    have hxc : ∀ y : A, y * x.val = x.val * y := Subalgebra.mem_center_iff.mp x.property
    let J := TwoSidedIdeal.mk' {a : A | ∃ b, b * x.val = a}
      ⟨0, zero_mul _⟩
      (by rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩; exact ⟨b + c, add_mul b c _⟩)
      (by rintro _ ⟨b, rfl⟩; exact ⟨-b, neg_mul b _⟩)
      (by rintro a _ ⟨b, rfl⟩; exact ⟨a * b, mul_assoc a b _⟩)
      (by rintro _ a ⟨b, rfl⟩; exact ⟨b * a, by rw [mul_assoc, hxc a, ← mul_assoc]⟩)
    have hmem (a : A) : a ∈ J ↔ ∃ b, b * x.val = a := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    obtain ⟨b, hb⟩ := (hmem 1).mp (IsSimpleRing.one_mem_of_ne_zero_mem J hxn ((hmem _).mpr ⟨1, one_mul _⟩))
    have hbx : x.val * b = 1 := (hxc b).symm.trans hb
    have hbc : b ∈ Subalgebra.center F A := by
      rw [Subalgebra.mem_center_iff]
      intro y
      calc
        y * b = (b * x.val) * y * b := by rw [hb, one_mul]
        _ = b * (x.val * y) * b := by simp only [mul_assoc]
        _ = b * (y * x.val) * b := by rw [hxc y]
        _ = b * y * (x.val * b) := by simp only [mul_assoc]
        _ = b * y := by rw [hbx, mul_one]
    exact ⟨⟨b, hbc⟩, Subtype.ext hbx⟩
  let _ : Field (Subalgebra.center F A) := hf.toField
  infer_instance

end CenterHelpers

section MotionCenter

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C)

def pullCenter {i j : I} {g : G} (p : N.ρ.act i g = j) :
    Subalgebra.center F (C j) ≃ₐ[F] Subalgebra.center F (C i) :=
  restrictCenter (N.M.pull p)

def pushCenter {i j : I} {g : G} (p : N.ρ.act i g = j) :
    (Subalgebra.center F (C i))ˣ ≃* (Subalgebra.center F (C j))ˣ :=
  Units.mapEquiv (N.pullCenter p).symm.toMulEquiv

theorem pullCenter_comp {i j k : I} {g h : G}
    (p : N.ρ.act i g = j) (q : N.ρ.act j h = k) (x : Subalgebra.center F (C k)) :
    N.pullCenter p (N.pullCenter q x) = N.pullCenter (Operators.chain p q) x := by
  apply Subtype.ext
  have hc := N.M.pull_comp p q x.val
  have hmem : N.M.pull (Operators.chain p q) x.val ∈ Subalgebra.center F (C i) :=
    (algEquiv_mem_center (N.M.pull (Operators.chain p q))).mpr x.property
  rw [Subalgebra.mem_center_iff.mp hmem (N.M.twist p q).val] at hc
  exact (N.M.twist p q).mul_left_inj.mp hc

theorem pullCenter_one (i : I) (x : Subalgebra.center F (C i)) :
    N.pullCenter (N.ρ.act_one i) x = x := by
  apply (N.pullCenter (N.ρ.act_one i)).injective
  have hc := N.pullCenter_comp (N.ρ.act_one i) (N.ρ.act_one i) x
  simpa only [one_mul] using hc

theorem pushCenter_one (i : I) (u : (Subalgebra.center F (C i))ˣ) :
    N.pushCenter (N.ρ.act_one i) u = u := by
  apply (Units.mapEquiv (N.pullCenter (N.ρ.act_one i)).toMulEquiv).injective
  apply Units.ext
  change N.pullCenter (N.ρ.act_one i) ((N.pullCenter (N.ρ.act_one i)).symm u.val) =
    N.pullCenter (N.ρ.act_one i) u.val
  rw [AlgEquiv.apply_symm_apply, N.pullCenter_one]

theorem pushCenter_comp {i j k : I} {g h : G}
    (p : N.ρ.act i g = j) (q : N.ρ.act j h = k) (u : (Subalgebra.center F (C i))ˣ) :
    N.pushCenter q (N.pushCenter p u) = N.pushCenter (Operators.chain p q) u := by
  apply (Units.mapEquiv (N.pullCenter (Operators.chain p q)).toMulEquiv).injective
  apply Units.ext
  change N.pullCenter (Operators.chain p q)
      ((N.pullCenter q).symm ((N.pullCenter p).symm u.val)) =
    N.pullCenter (Operators.chain p q) ((N.pullCenter (Operators.chain p q)).symm u.val)
  rw [← N.pullCenter_comp p q, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

theorem pushCenter_heq {j j1 j2 : I} {g : G}
    (p1 : N.ρ.act j g = j1) (p2 : N.ρ.act j g = j2) (h : j1 = j2)
    (u : (Subalgebra.center F (C j))ˣ) :
    N.pushCenter p1 u ≍ N.pushCenter p2 u := by
  subst h
  rfl

end MotionCenter

namespace Guide

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {N : Network F G I C} {n : ℕ} (D : N.Guide)

def srcRatio {i j : I} (a b : N.Arrival n i j) (g : G) : (C j)ˣ :=
  ((D.arc b).cost false g)⁻¹ * (D.arc a).cost false g

def tgtRatio {i j : I} (a b : N.Arrival n i j) : (C j)ˣ :=
  (D.arc a).cost true 1 * ((D.arc b).cost true 1)⁻¹

variable (c : N.Coherent n) (same : ∀ i j, D.Uniform n i j)

include c same

theorem srcRatio_central {i j : I} (a b : N.Arrival n i j) (g : G) :
    (D.srcRatio a b g).val ∈ Subalgebra.center F (C j) := by
  let ua := (D.arc a).cost false g
  let ub := (D.arc b).cost false g
  have hcomm : ∀ y : C j, y * (ua * ub⁻¹).val = (ua * ub⁻¹).val * y := by
    intro y
    let p := N.step i g
    let q := N.step j g
    let x := p.pull.symm ((D.arc a).map.symm y)
    have ha := (D.law c a g).natural x
    have hb := (D.law c b g).natural x
    have hm : (D.arc a).map = (D.arc b).map := same i j a b
    have hms : (D.arc (a.shift g)).map = (D.arc (b.shift g)).map :=
      same (N.ρ.act i g) (N.ρ.act j g) (a.shift g) (b.shift g)
    have hpx : (D.arc a).map (p.pull x) = y := by simp [x]
    rw [hpx] at ha
    rw [← hm, hpx, ← hms] at hb
    change y * ua.val = ua.val * q.pull ((D.arc (a.shift g)).map x) at ha
    change y * ub.val = ub.val * q.pull ((D.arc (a.shift g)).map x) at hb
    have e : (ua⁻¹).val * y * ua.val = (ub⁻¹).val * y * ub.val := by
      have h1 := congrArg ((ua⁻¹).val * ·) ha
      have h2 := congrArg ((ub⁻¹).val * ·) hb
      simp only [← mul_assoc, Units.inv_mul, one_mul] at h1 h2
      exact h1.trans h2.symm
    have h3 := congrArg (fun z => ua.val * z * (ub⁻¹).val) e
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] at h3
    change y * (ua.val * (ub⁻¹).val) = ua.val * (ub⁻¹).val * y
    simpa only [mul_assoc] using h3
  have hswap : (ub⁻¹ * ua).val = (ua * ub⁻¹).val := by
    have h4 := congrArg ((ub⁻¹).val * ·) (hcomm ub.val)
    simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] at h4
    exact h4.symm
  rw [Subalgebra.mem_center_iff]
  intro y
  change y * (ub⁻¹ * ua).val = (ub⁻¹ * ua).val * y
  rw [hswap]
  exact hcomm y

omit c in
theorem srcRatio_one {i j : I} (a b : N.Arrival n i j) :
    D.srcRatio a b 1 = 1 := by
  rw [srcRatio, D.equal_one same a b, inv_mul_cancel]

theorem srcRatio_mul {i j : I} (a b : N.Arrival n i j) (g h : G) :
    D.srcRatio a b (g * h) =
      D.srcRatio a b g *
        Arc.unitMap (N.step j g).pull (D.srcRatio (a.shift g) (b.shift g) h) := by
  have wa := (D.law c a g).weight false h
  have wb := (D.law c b g).weight false h
  rw [same i j a b] at wa
  let ti := Arc.unitMap (D.arc b).map ((N.step i g).twist h)
  let tj := (N.step j g).twist h
  let q := (N.step j g).pull
  have hmul : ((D.arc b).cost false (g * h))⁻¹ * (D.arc a).cost false (g * h) =
      tj⁻¹ * Arc.unitMap q ((D.arc (b.shift g)).cost false h)⁻¹ *
        (((D.arc b).cost false g)⁻¹ * (D.arc a).cost false g) *
        Arc.unitMap q ((D.arc (a.shift g)).cost false h) * tj := by
    calc
      ((D.arc b).cost false (g * h))⁻¹ * (D.arc a).cost false (g * h)
          = (ti * (D.arc b).cost false (g * h))⁻¹ * (ti * (D.arc a).cost false (g * h)) := by
            simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      _ = ((D.arc b).cost false g * Arc.unitMap q ((D.arc (b.shift g)).cost false h) * tj)⁻¹ *
            ((D.arc a).cost false g * Arc.unitMap q ((D.arc (a.shift g)).cost false h) * tj) := by
            rw [wa, wb]
      _ = _ := by
            simp only [mul_inv_rev, map_inv, mul_assoc]
  change _ = D.srcRatio a b g * Arc.unitMap q (D.srcRatio (a.shift g) (b.shift g) h)
  rw [srcRatio, hmul]
  have hc1 := Subalgebra.mem_center_iff.mp (D.srcRatio_central c same a b g)
  have hc2 := Subalgebra.mem_center_iff.mp
    ((algEquiv_mem_center q).mpr (D.srcRatio_central c same (a.shift g) (b.shift g) h))
  apply Units.ext
  have hcomm1 : (tj⁻¹ * Arc.unitMap q ((D.arc (b.shift g)).cost false h)⁻¹).val *
      (D.srcRatio a b g).val =
      (D.srcRatio a b g).val * (tj⁻¹ * Arc.unitMap q ((D.arc (b.shift g)).cost false h)⁻¹).val :=
    hc1 _
  have hcomm2 : tj.val * (Arc.unitMap q (D.srcRatio (a.shift g) (b.shift g) h)).val =
      (Arc.unitMap q (D.srcRatio (a.shift g) (b.shift g) h)).val * tj.val :=
    hc2 tj.val
  have hcomm3 : (tj⁻¹).val * (Arc.unitMap q (D.srcRatio (a.shift g) (b.shift g) h)).val =
      (Arc.unitMap q (D.srcRatio (a.shift g) (b.shift g) h)).val * (tj⁻¹).val := by
    have h' := congrArg (fun z => (tj⁻¹).val * z * (tj⁻¹).val) hcomm2
    simpa only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] using h'.symm
  change (tj⁻¹ * Arc.unitMap q ((D.arc (b.shift g)).cost false h)⁻¹).val *
      (D.srcRatio a b g).val *
      (Arc.unitMap q ((D.arc (a.shift g)).cost false h)).val * tj.val = _
  rw [hcomm1]
  change (D.srcRatio a b g).val *
      ((tj⁻¹).val * (Arc.unitMap q ((D.arc (b.shift g)).cost false h)⁻¹).val) *
      (Arc.unitMap q ((D.arc (a.shift g)).cost false h)).val * tj.val = _
  have hprod : (Arc.unitMap q ((D.arc (b.shift g)).cost false h)⁻¹).val *
      (Arc.unitMap q ((D.arc (a.shift g)).cost false h)).val =
      (Arc.unitMap q (D.srcRatio (a.shift g) (b.shift g) h)).val := by
    rw [← Units.val_mul, ← map_mul, srcRatio]
  rw [mul_assoc (D.srcRatio a b g).val, mul_assoc (D.srcRatio a b g).val,
    mul_assoc (tj⁻¹).val, hprod, hcomm3, mul_assoc, Units.inv_mul, mul_one]
  rfl

theorem solution_ratio {i j r s : I} {g : G} (hg : g ∈ N.solutions true)
    (p : N.ρ.act i g = r) (q : N.ρ.act j g = s) (a b : N.Arrival n i j) :
    D.srcRatio a b g =
      Arc.unitMap (N.M.pull q) (D.tgtRatio (a.move p q) (b.move p q))⁻¹ := by
  obtain ⟨v, hv⟩ := hg
  have hpass (u : N.Arrival n i j) : (D.arc u).out true g (v i) = v j :=
    (D.walk u).pass hv
  have hcost : (D.arc a).cost true g = (D.arc b).cost true g := by
    have e := (hpass a).trans (hpass b).symm
    rw [Arc.out, Arc.out, same i j a b] at e
    exact mul_left_cancel e
  have wa := (D.move c a p q).weight true 1
  have wb := (D.move c b p q).weight true 1
  rw [mul_one, same i j a b, hcost] at wa
  rw [mul_one] at wb
  have eq := mul_right_cancel (wa.symm.trans wb)
  dsimp only [Step.fromMotion] at eq
  rw [srcRatio, tgtRatio, mul_inv_rev, inv_inv, map_mul, map_inv]
  have h := congrArg (fun z => ((D.arc b).cost false g)⁻¹ * z *
      (Arc.unitMap (N.M.pull q) ((D.arc (a.move p q)).cost true 1))⁻¹) eq
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right, mul_inv_cancel, mul_one] using h

theorem reject_noncentral {i j : I} (a b : N.Arrival n i j)
    (h : (D.tgtRatio a b).val ∉ Subalgebra.center F (C j)) :
    N.solutions true = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  let a' := a.shift g⁻¹
  let b' := b.shift g⁻¹
  have hp : N.ρ.act (N.ρ.act i g⁻¹) g = i := N.ρ.inv_act i g
  have hq : N.ρ.act (N.ρ.act j g⁻¹) g = j := N.ρ.inv_act j g
  have ha' : a'.move hp hq = a := Subtype.ext (N.ρ.inv_act a.val g)
  have hb' : b'.move hp hq = b := Subtype.ext (N.ρ.inv_act b.val g)
  have hr := D.solution_ratio c same hg hp hq a' b'
  rw [ha', hb'] at hr
  have hc := D.srcRatio_central c same a' b' g
  rw [hr] at hc
  have hinv : ((D.tgtRatio a b)⁻¹).val ∈ Subalgebra.center F (C j) :=
    (algEquiv_mem_center (N.M.pull hq)).mp hc
  exact h (by simpa using unit_inv_mem_center hinv)

def srcCenter {i j : I} (a b : N.Arrival n i j) (g : G) :
    (Subalgebra.center F (C j))ˣ :=
  toCenterUnit (D.srcRatio a b g) (D.srcRatio_central c same a b g)

omit c same in
abbrev OptionPair (N : Network F G I C) (n : ℕ) :=
  (p : I × I) × (N.Arrival n p.1 p.2 × N.Arrival n p.1 p.2)

omit c same in
abbrev Triple (N : Network F G I C) (n : ℕ) :=
  (p : OptionPair N n) × (Subalgebra.center F (C p.1.2))ˣ

omit c same in
private theorem optionPair_ext {p1 p2 : I × I}
    (a1 b1 : N.Arrival n p1.1 p1.2) (a2 b2 : N.Arrival n p2.1 p2.2)
    (hp : p1 = p2) (ha : a1.val = a2.val) (hb : b1.val = b2.val) :
    (⟨p1, a1, b1⟩ : OptionPair N n) = ⟨p2, a2, b2⟩ := by
  subst hp
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb)))

omit c same in
def optionAction (N : Network F G I C) (n : ℕ) : RightAction G (OptionPair N n) where
  act p g := ⟨(N.ρ.act p.1.1 g, N.ρ.act p.1.2 g), p.2.1.shift g, p.2.2.shift g⟩
  act_one p := by
    rcases p with ⟨⟨i, j⟩, a, b⟩
    exact optionPair_ext _ _ _ _ (Prod.ext (N.ρ.act_one i) (N.ρ.act_one j))
      (N.ρ.act_one a.val) (N.ρ.act_one b.val)
  act_mul p g h := by
    rcases p with ⟨⟨i, j⟩, a, b⟩
    exact optionPair_ext _ _ _ _ (Prod.ext (N.ρ.act_mul i g h) (N.ρ.act_mul j g h))
      (N.ρ.act_mul a.val g h) (N.ρ.act_mul b.val g h)

theorem srcCenter_one {i j : I} (a b : N.Arrival n i j) :
    D.srcCenter c same a b 1 = 1 :=
  Units.ext (Subtype.ext (congrArg Units.val (D.srcRatio_one same a b)))

theorem srcCenter_mul {i j : I} (a b : N.Arrival n i j) (g h : G) :
    D.srcCenter c same a b (g * h) =
      D.srcCenter c same a b g *
        Units.map (N.pullCenter (show N.ρ.act j g = _ from rfl)).toMonoidHom
          (D.srcCenter c same (a.shift g) (b.shift g) h) :=
  Units.ext (Subtype.ext (congrArg Units.val (D.srcRatio_mul c same a b g h)))

theorem srcCenter_move {i j r s : I} {g : G} (p : N.ρ.act i g = r) (q : N.ρ.act j g = s)
    (a b : N.Arrival n i j) (h : G) :
    D.srcCenter c same a b (g * h) =
      D.srcCenter c same a b g *
        Units.map (N.pullCenter q).toMonoidHom
          (D.srcCenter c same (a.move p q) (b.move p q) h) := by
  subst r s
  exact D.srcCenter_mul c same a b g h

def tripleAction : RightAction G (Triple N n) where
  act x g :=
    ⟨(optionAction N n).act x.1 g,
      N.pushCenter (show N.ρ.act x.1.1.2 g = _ from rfl)
        ((D.srcCenter c same x.1.2.1 x.1.2.2 g)⁻¹ * x.2)⟩
  act_one x := by
    rcases x with ⟨⟨⟨i, j⟩, a, b⟩, u⟩
    have hp := (optionAction N n).act_one ⟨(i, j), a, b⟩
    refine Sigma.ext hp ?_
    have hj := N.ρ.act_one j
    have hu : N.pushCenter hj ((D.srcCenter c same a b 1)⁻¹ * u) = u := by
      rw [D.srcCenter_one c same, inv_one, one_mul, N.pushCenter_one]
    exact (N.pushCenter_heq (show N.ρ.act j 1 = _ from rfl) hj hj _).trans (heq_of_eq hu)
  act_mul x g h := by
    rcases x with ⟨⟨⟨i, j⟩, a, b⟩, u⟩
    have hp := (optionAction N n).act_mul ⟨(i, j), a, b⟩ g h
    refine Sigma.ext hp ?_
    have hj := N.ρ.act_mul j g h
    have hmul :
        N.pushCenter (Operators.chain (show N.ρ.act j g = _ from rfl)
            (show N.ρ.act (N.ρ.act j g) h = _ from rfl))
          ((D.srcCenter c same a b (g * h))⁻¹ * u) =
        N.pushCenter (show N.ρ.act (N.ρ.act j g) h = _ from rfl)
          ((D.srcCenter c same (a.shift g) (b.shift g) h)⁻¹ *
            N.pushCenter (show N.ρ.act j g = _ from rfl)
              ((D.srcCenter c same a b g)⁻¹ * u)) := by
      rw [← N.pushCenter_comp (show N.ρ.act j g = _ from rfl)
          (show N.ρ.act (N.ρ.act j g) h = _ from rfl),
        D.srcCenter_mul c same a b g h, mul_inv_rev,
        mul_comm _ (D.srcCenter c same a b g)⁻¹,
        map_mul, map_mul, map_mul, map_mul, mul_assoc]
      have hback :
          N.pushCenter (show N.ρ.act j g = _ from rfl)
            (Units.map (N.pullCenter (show N.ρ.act j g = _ from rfl)).toMonoidHom
              (D.srcCenter c same (a.shift g) (b.shift g) h))⁻¹ =
          (D.srcCenter c same (a.shift g) (b.shift g) h)⁻¹ := by
        rw [map_inv]
        apply congrArg Inv.inv
        apply Units.ext
        exact AlgEquiv.symm_apply_apply _ _
      rw [hback, map_mul (N.pushCenter (show N.ρ.act (N.ρ.act j g) h = _ from rfl)),
        map_mul (N.pushCenter (show N.ρ.act j g = _ from rfl)),
        map_mul (N.pushCenter (show N.ρ.act (N.ρ.act j g) h = _ from rfl)), mul_left_comm]
    exact (N.pushCenter_heq (show N.ρ.act j (g * h) = _ from rfl)
      (Operators.chain (show N.ρ.act j g = _ from rfl)
        (show N.ρ.act (N.ρ.act j g) h = _ from rfl)) hj _).trans (heq_of_eq hmul)

omit c same in
def srcMark : Set (Triple N n) := {x | x.2 = 1}

omit c same in
def tgtMark (ht : ∀ i j (a b : N.Arrival n i j),
    (D.tgtRatio a b).val ∈ Subalgebra.center F (C j)) : Set (Triple N n) :=
  {x | x.2 = toCenterUnit (D.tgtRatio x.1.2.1 x.1.2.2) (ht _ _ _ _)}

def scalarTransporter (ht : ∀ i j (a b : N.Arrival n i j),
    (D.tgtRatio a b).val ∈ Subalgebra.center F (C j)) : Set G :=
  {g | ∀ x : Triple N n, x ∈ srcMark ↔ (D.tripleAction c same).act x g ∈ D.tgtMark ht}

theorem solutions_subset_scalarTransporter (ht : ∀ i j (a b : N.Arrival n i j),
    (D.tgtRatio a b).val ∈ Subalgebra.center F (C j)) :
    N.solutions true ⊆ D.scalarTransporter c same ht := by
  intro g hg x
  rcases x with ⟨⟨⟨i, j⟩, a, b⟩, u⟩
  have hr := D.solution_ratio c same hg (show N.ρ.act i g = _ from rfl)
    (show N.ρ.act j g = _ from rfl) a b
  have hpush : N.pushCenter (show N.ρ.act j g = _ from rfl) (D.srcCenter c same a b g)⁻¹ =
      toCenterUnit (D.tgtRatio (a.shift g) (b.shift g)) (ht _ _ _ _) := by
    apply (Units.mapEquiv (N.pullCenter (show N.ρ.act j g = _ from rfl)).toMulEquiv).injective
    apply Units.ext
    apply Subtype.ext
    have h1 : ((Units.mapEquiv (N.pullCenter (show N.ρ.act j g = _ from rfl)).toMulEquiv
        (N.pushCenter (show N.ρ.act j g = _ from rfl) (D.srcCenter c same a b g)⁻¹)).val :
          Subalgebra.center F (C j)).val = ((D.srcRatio a b g)⁻¹).val := by
      change N.M.pull (show N.ρ.act j g = _ from rfl)
        ((N.M.pull (show N.ρ.act j g = _ from rfl)).symm ((D.srcRatio a b g)⁻¹).val) = _
      exact AlgEquiv.apply_symm_apply _ _
    have h2 : ((Units.mapEquiv (N.pullCenter (show N.ρ.act j g = _ from rfl)).toMulEquiv
        (toCenterUnit (D.tgtRatio (a.shift g) (b.shift g)) (ht _ _ _ _))).val :
          Subalgebra.center F (C j)).val =
        (Arc.unitMap (N.M.pull (show N.ρ.act j g = _ from rfl))
          (D.tgtRatio (a.shift g) (b.shift g))).val := rfl
    rw [h1, h2]
    have hinv := congrArg (fun z : (C j)ˣ => z⁻¹.val) hr
    have hsh_a : a.move (show N.ρ.act i g = _ from rfl) (show N.ρ.act j g = _ from rfl) = a.shift g := rfl
    have hsh_b : b.move (show N.ρ.act i g = _ from rfl) (show N.ρ.act j g = _ from rfl) = b.shift g := rfl
    rw [hsh_a, hsh_b] at hinv
    simpa only [map_inv, inv_inv] using hinv
  change u = 1 ↔
    N.pushCenter (show N.ρ.act j g = _ from rfl) ((D.srcCenter c same a b g)⁻¹ * u) =
      toCenterUnit (D.tgtRatio (a.shift g) (b.shift g)) (ht _ _ _ _)
  rw [map_mul, hpush]
  constructor
  · rintro rfl
    rw [map_one, mul_one]
  · intro h
    have h1 : N.pushCenter (show N.ρ.act j g = _ from rfl) u = 1 :=
      mul_left_cancel (h.trans (mul_one _).symm)
    exact (N.pushCenter (show N.ρ.act j g = _ from rfl)).injective (h1.trans (map_one _).symm)

theorem scalarTransporter_ne_univ {l : List G}
    (ht : ∀ i j (a b : N.Arrival n i j),
      (D.tgtRatio a b).val ∈ Subalgebra.center F (C j))
    (hfail : ¬ D.Test l n) :
    D.scalarTransporter c same ht ≠ Set.univ := by
  intro huniv
  have hall : ∀ g : G, g ∈ D.scalarTransporter c same ht := fun g => huniv ▸ Set.mem_univ g
  have htgt : D.Equal n true 1 := by
    intro i j a b
    have h1 := (hall 1 ⟨⟨(i, j), a, b⟩, 1⟩).mp rfl
    rw [(D.tripleAction c same).act_one] at h1
    change (1 : (Subalgebra.center F (C j))ˣ) =
      toCenterUnit (D.tgtRatio a b) (ht i j a b) at h1
    have hval : (1 : (C j)ˣ) = D.tgtRatio a b :=
      Units.ext (congrArg (fun u : (Subalgebra.center F (C j))ˣ => u.val.val) h1)
    rw [tgtRatio] at hval
    exact (mul_inv_eq_one.mp hval.symm)
  have hsrc : ∀ g ∈ letters l, D.Equal n false g := by
    intro g _ i j a b
    have hg := (hall g ⟨⟨(i, j), a, b⟩, 1⟩).mp rfl
    change N.pushCenter (show N.ρ.act j g = _ from rfl) ((D.srcCenter c same a b g)⁻¹ * 1) =
      toCenterUnit (D.tgtRatio (a.shift g) (b.shift g)) (ht _ _ _ _) at hg
    have htriv : toCenterUnit (D.tgtRatio (a.shift g) (b.shift g)) (ht _ _ _ _) = 1 := by
      apply Units.ext
      apply Subtype.ext
      change (D.tgtRatio (a.shift g) (b.shift g)).val = 1
      rw [tgtRatio, htgt (a.shift g) (b.shift g), mul_inv_cancel]
      rfl
    rw [mul_one, htriv] at hg
    have hinv : (D.srcCenter c same a b g)⁻¹ = 1 :=
      (N.pushCenter (show N.ρ.act j g = _ from rfl)).injective (hg.trans (map_one _).symm)
    have h1 : D.srcRatio a b g = 1 := by
      have := congrArg (fun u : (Subalgebra.center F (C j))ˣ => u.val.val) (inv_eq_one.mp hinv)
      exact Units.ext this
    rw [srcRatio] at h1
    exact (inv_mul_eq_one.mp h1).symm
  exact hfail ⟨same, htgt, hsrc⟩

omit c same in
private theorem option_index [Finite I] [Finite G] (p0 : OptionPair N n) :
    ((optionAction N n).stabilizer p0).index ≤ Nat.card (OptionPair N n) := by
  let H := (optionAction N n).stabilizer p0
  let f : G ⧸ H → OptionPair N n := fun q => (optionAction N n).act p0 q.out⁻¹
  have hf : Function.Injective f := by
    intro q r hqr
    have hm : q.out⁻¹ * r.out ∈ H := by
      change (optionAction N n).act p0 (q.out⁻¹ * r.out) = p0
      rw [(optionAction N n).act_mul]
      change (optionAction N n).act (f q) r.out = p0
      rw [hqr]
      exact (optionAction N n).inv_act p0 r.out
    have hmk : (QuotientGroup.mk q.out : G ⧸ H) = QuotientGroup.mk r.out :=
      QuotientGroup.eq.mpr hm
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hmk
  rw [Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective f hf

theorem triple_stabilizer_index [∀ i, IsSimpleRing (C i)] [∀ i, Finite (C i)] [Finite I]
    {X : Type} [Fintype X] (π : G →* Equiv.Perm X) (hinj : Function.Injective π)
    (x : Triple N n) :
    ((D.tripleAction c same).stabilizer x).index ≤
      2 ^ (2 * Fintype.card X) * Nat.card (OptionPair N n) := by
  let _ : Finite G := Finite.of_injective π hinj
  rcases x with ⟨⟨⟨i, j⟩, a, b⟩, u⟩
  let p0 : OptionPair N n := ⟨(i, j), a, b⟩
  let H : Subgroup G := (optionAction N n).stabilizer p0
  have h1 (g : H) : N.ρ.act i g.val = i := congrArg (fun p : OptionPair N n => p.1.1) g.property
  have h2 (g : H) : N.ρ.act j g.val = j := congrArg (fun p : OptionPair N n => p.1.2) g.property
  have ha (g : H) : a.move (h1 g) (h2 g) = a := by
    apply Subtype.ext
    have hact : (optionAction N n).act p0 g.val = p0 := g.property
    have h2' : ((optionAction N n).act p0 g.val).2.1.val = p0.2.1.val := by rw [hact]
    exact h2'
  have hb (g : H) : b.move (h1 g) (h2 g) = b := by
    apply Subtype.ext
    have hact : (optionAction N n).act p0 g.val = p0 := g.property
    have h2' : ((optionAction N n).act p0 g.val).2.2.val = p0.2.2.val := by rw [hact]
    exact h2'
  let Z := Subalgebra.center F (C j)
  have hZcomm : IsMulCommutative (Z ≃ₐ[F] Z) := center_algEquiv_comm (F := F) (A := C j)
  let aut : H →* (Z ≃ₐ[F] Z) := {
    toFun := fun g => N.pullCenter (h2 g)
    map_one' := AlgEquiv.ext (N.pullCenter_one j)
    map_mul' := fun g k => AlgEquiv.ext fun z => (N.pullCenter_comp (h2 g) (h2 k) z).symm }
  let K : Subgroup H := aut.ker
  let coc : K →* Zˣ := {
    toFun := fun g => D.srcCenter c same a b g.val.val
    map_one' := D.srcCenter_one c same a b
    map_mul' := fun g k => by
      change D.srcCenter c same a b (g.val.val * k.val.val) = _
      rw [D.srcCenter_move c same (h1 g.val) (h2 g.val) a b k.val.val, ha g.val, hb g.val]
      have hker : N.pullCenter (h2 g.val) = 1 := g.property
      rw [hker]
      rfl }
  let L : Subgroup H := coc.ker.map K.subtype
  have hLK : L ≤ K := by
    rintro g ⟨k, _, rfl⟩
    exact k.property
  have hL_norm : L.Normal := by
    constructor
    intro g hg t
    obtain ⟨k, hk, rfl⟩ := hg
    have htg : t * k.val * t⁻¹ ∈ K := aut.normal_ker.conj_mem k.val k.property t
    refine ⟨⟨t * k.val * t⁻¹, htg⟩, ?_, rfl⟩
    change D.srcCenter c same a b (t.val * k.val.val * t⁻¹.val) = 1
    rw [mul_assoc, D.srcCenter_move c same (h1 t) (h2 t) a b (k.val.val * t⁻¹.val),
      ha t, hb t, D.srcCenter_move c same (h1 k.val) (h2 k.val) a b t⁻¹.val,
      ha k.val, hb k.val]
    have hke : D.srcCenter c same a b k.val.val = 1 := hk
    have hkp : N.pullCenter (h2 k.val) = 1 := k.property
    rw [hke, one_mul, hkp]
    have hstep := D.srcCenter_move c same (h1 t) (h2 t) a b t⁻¹.val
    rw [ha t, hb t] at hstep
    change D.srcCenter c same a b t.val *
      Units.map (N.pullCenter (h2 t)).toMonoidHom (D.srcCenter c same a b t⁻¹.val) = 1
    rw [← hstep]
    change D.srcCenter c same a b (t.val * t.val⁻¹) = 1
    rw [mul_inv_cancel, D.srcCenter_one c same]
  have hsolv : Group.IsSolvable (H ⧸ L) := by
    let q : H ⧸ L →* H ⧸ K := QuotientGroup.map L K (MonoidHom.id H) hLK
    have hHK_comm : IsMulCommutative (H ⧸ K) := by
      have hinj' : Function.Injective (QuotientGroup.kerLift aut) :=
        QuotientGroup.kerLift_injective aut
      exact ⟨⟨fun x y => hinj' (by rw [map_mul, map_mul, hZcomm.is_comm.comm])⟩⟩
    have hker_comm : IsMulCommutative q.ker := by
      constructor
      constructor
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨gx, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨gy, rfl⟩ := QuotientGroup.mk_surjective y
      have hgx : gx ∈ K := (QuotientGroup.eq_one_iff gx).mp hx
      have hgy : gy ∈ K := (QuotientGroup.eq_one_iff gy).mp hy
      apply Subtype.ext
      change QuotientGroup.mk (gx * gy) = QuotientGroup.mk (gy * gx)
      rw [QuotientGroup.eq]
      refine ⟨⟨(gx * gy)⁻¹ * (gy * gx),
        K.mul_mem (K.inv_mem (K.mul_mem hgx hgy)) (K.mul_mem hgy hgx)⟩, ?_, rfl⟩
      change coc ⟨(gx * gy)⁻¹ * (gy * gx), _⟩ = 1
      have : (⟨(gx * gy)⁻¹ * (gy * gx), _⟩ : K) =
          (⟨gx, hgx⟩ * ⟨gy, hgy⟩)⁻¹ * (⟨gy, hgy⟩ * ⟨gx, hgx⟩) := rfl
      rw [this, map_mul, map_inv, map_mul, map_mul, mul_comm (coc ⟨gy, hgy⟩), inv_mul_cancel]
    have _ : Group.IsSolvable (H ⧸ K) := inferInstance
    have _ : Group.IsSolvable q.ker := inferInstance
    exact Group.isSolvable_of_ker_le_range q.ker.subtype q (by simp)
  have hL_index : L.index ≤ 2 ^ (2 * Fintype.card X) := by
    have hq := GI.abelianOrder.quotient L
    rw [GI.abelianOrder.of_solvable (H ⧸ L)] at hq
    have hb := GI.abelianOrder.faithful (π.comp H.subtype) (hinj.comp H.subtype_injective)
    rw [Subgroup.index_eq_card]
    refine (Nat.le_mul_of_pos_left _ (GI.abelianOrder.pos L)).trans ?_
    rw [← hq, pow_mul]
    apply hb.trans
    rw [Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hL_le_stab : L.map H.subtype ≤ (D.tripleAction c same).stabilizer ⟨p0, u⟩ := by
    rintro g ⟨h, hh, rfl⟩
    obtain ⟨k, hk, rfl⟩ := hh
    change (D.tripleAction c same).act ⟨p0, u⟩ k.val.val = ⟨p0, u⟩
    have hp : (optionAction N n).act p0 k.val.val = p0 := k.val.property
    refine Sigma.ext hp ?_
    have hj : N.ρ.act j k.val.val = j := h2 k.val
    have hke : D.srcCenter c same a b k.val.val = 1 := hk
    have hkp : N.pullCenter hj = 1 := k.property
    have hu : N.pushCenter hj ((D.srcCenter c same a b k.val.val)⁻¹ * u) = u := by
      rw [hke, inv_one, one_mul]
      apply (Units.mapEquiv (N.pullCenter hj).toMulEquiv).injective
      apply Units.ext
      change N.pullCenter hj ((N.pullCenter hj).symm u.val) = N.pullCenter hj u.val
      rw [AlgEquiv.apply_symm_apply, hkp]
      rfl
    exact (N.pushCenter_heq (show N.ρ.act j k.val.val = _ from rfl) hj hj _).trans (heq_of_eq hu)
  have hle_idx : ((D.tripleAction c same).stabilizer ⟨p0, u⟩).index ≤ (L.map H.subtype).index :=
    Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_dvd_of_le hL_le_stab)
  rw [Subgroup.index_map_subtype] at hle_idx
  exact hle_idx.trans (Nat.mul_le_mul hL_index (option_index (N := N) (n := n) p0))

end Guide
end Network
end GI.Auxiliary.SingleExponential.Operators.Paths
