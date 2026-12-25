module

public import GIModel.Action
public import Mathlib.Algebra.Algebra.Equiv

@[expose] public section

/-!
# Corrections in moving coefficient algebras

A lift at a label acts by conjugation from the destination to the source.
Its product defect belongs to the source algebra. Recording the endpoints
as equations keeps the operations free of casts, even around a closed walk.
The lift at the identity may be arbitrary.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

variable {G I : Type*} [Group G] {ρ : RightAction G I}
    {i j k l : I} {g h t : G}

theorem chain (p : ρ.act i g = j) (q : ρ.act j h = k) : ρ.act i (g * h) = k :=
  by rw [ρ.act_mul, p, q]

structure Motion (F : Type*) [Field F] (ρ : RightAction G I) (C : I → Type*)
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] where
  pull : ∀ {i j g}, ρ.act i g = j → C j ≃ₐ[F] C i
  twist : ∀ {i j k g h}, ρ.act i g = j → ρ.act j h = k → (C i)ˣ
  unit : ∀ i, (C i)ˣ
  pull_comp : ∀ {i j k g h} (p : ρ.act i g = j) (q : ρ.act j h = k) (x : C k),
    pull p (pull q x) * (twist p q).val = (twist p q).val * pull (chain p q) x
  cocycle : ∀ {i j k l g h t} (p : ρ.act i g = j) (q : ρ.act j h = k)
    (r : ρ.act k t = l), twist p q * twist (chain p q) r =
      Units.map (pull p).toMonoidHom (twist q r) * twist p (chain q r)
  identity : ∀ i, Units.map (pull (ρ.act_one i)).toMonoidHom (unit i) *
    twist (ρ.act_one i) (ρ.act_one i) = 1

namespace Motion

variable {F : Type*} [Field F] {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (M : Motion F ρ C)

def send (p : ρ.act i g = j) : (C j)ˣ →* (C i)ˣ := Units.map (M.pull p).toMonoidHom

@[simp] theorem send_val (p : ρ.act i g = j) (x : (C j)ˣ) :
    (M.send p x).val = M.pull p x.val := rfl

theorem send_bijective (p : ρ.act i g = j) : Function.Bijective (M.send p) :=
  ⟨fun _ _ e => Units.ext ((M.pull p).injective (congrArg Units.val e)),
   fun x => ⟨Units.map (M.pull p).symm.toMonoidHom x,
     Units.ext ((M.pull p).apply_symm_apply x.val)⟩⟩

def mul (p : ρ.act i g = j) (q : ρ.act j h = k) (a : (C i)ˣ) (b : (C j)ˣ) : (C i)ˣ :=
  a * M.send p b * M.twist p q

theorem mul_end {k' : I} (p : ρ.act i g = j) (q : ρ.act j h = k)
    (q' : ρ.act j h = k') (a : (C i)ˣ) (b : (C j)ˣ) :
    M.mul p q a b = M.mul p q' a b := by
  cases q
  cases q'
  rfl

theorem assoc (p : ρ.act i g = j) (q : ρ.act j h = k) (r : ρ.act k t = l)
    (a : (C i)ˣ) (b : (C j)ˣ) (c : (C k)ˣ) :
    M.mul (chain p q) r (M.mul p q a b) c = M.mul p (chain q r) a (M.mul q r b c) := by
  have hc : M.send p (M.send q c) * M.twist p q =
      M.twist p q * M.send (chain p q) c := Units.ext (M.pull_comp p q c.val)
  unfold mul
  rw [map_mul, map_mul, mul_assoc (a * _), ← hc]
  simp only [mul_assoc, M.cocycle p q r, send]

theorem cancel_left (p : ρ.act i g = j) (q : ρ.act j h = k) (a : (C i)ˣ) :
    Function.Injective (M.mul p q a) :=
  fun _ _ e => (M.send_bijective p).1 (mul_left_cancel (mul_right_cancel e))

theorem cancel_right (p : ρ.act i g = j) (q : ρ.act j h = k) (b : (C j)ˣ) :
    Function.Injective (fun a => M.mul p q a b) :=
  fun _ _ e => mul_right_cancel (mul_right_cancel e)

private theorem idem (i : I) :
    M.mul (ρ.act_one i) (ρ.act_one i) (M.unit i) (M.unit i) = M.unit i := by
  rw [mul, mul_assoc, send, M.identity i, mul_one]

@[simp] theorem unit_mul (p : ρ.act i g = j) (b : (C i)ˣ) :
    M.mul (ρ.act_one i) p (M.unit i) b = b := by
  apply M.cancel_left (ρ.act_one i) p (M.unit i)
  simpa only [one_mul, M.idem] using
    (M.assoc (ρ.act_one i) (ρ.act_one i) p (M.unit i) (M.unit i) b).symm

@[simp] theorem mul_unit (p : ρ.act i g = j) (a : (C i)ˣ) :
    M.mul p (ρ.act_one j) a (M.unit j) = a := by
  apply M.cancel_right p (ρ.act_one j) (M.unit j)
  simpa only [one_mul, mul_one, M.idem] using
    M.assoc p (ρ.act_one j) (ρ.act_one j) a (M.unit j) (M.unit j)

theorem exists_inverse (p : ρ.act i g = j) (a : (C i)ˣ) :
    ∃ b, M.mul p ((ρ.act_eq_iff i j g).mp p) a b = M.unit i := by
  let q := (ρ.act_eq_iff i j g).mp p
  obtain ⟨b,hb⟩ := (M.send_bijective p).2 (a⁻¹ * M.unit i * (M.twist p q)⁻¹)
  exact ⟨b,by rw [mul, hb, ← mul_assoc, mul_inv_cancel_left, inv_mul_cancel_right]⟩

theorem ratio (p : ρ.act i g = j) (q : ρ.act j h = k)
    (a a' : (C i)ˣ) (b b' : (C j)ˣ) :
    M.mul p q a b * (M.mul p q a' b')⁻¹ =
      a * a'⁻¹ * (a' * M.send p (b * b'⁻¹) * a'⁻¹) := by
  simp only [mul, map_mul, map_inv, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left, mul_inv_cancel_left]

end Motion

end GI.Auxiliary.SingleExponential.Operators
