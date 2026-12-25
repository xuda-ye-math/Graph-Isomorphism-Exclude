module

public import GIMachine.First.Atom.Prime.Arithmetic
public import GIMachine.Graph.Rooted.Formula.Tabulate
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Unary field coordinates

A coefficient is represented by its canonical natural residue. A formula
for the modulus is an explicit resource, so the same program works for a
varying prime whose value has a polynomial bound.
-/

namespace GI.RAM.Quartic

open Formula

def Coeff {α : Type} (Γ : Context α) {p : α → ℕ} (x : ∀ a, ZMod (p a)) : Prop :=
  Num Γ (fun a => (x a).val)

namespace Coeff

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p m n : α → ℕ}
    {x y : ∀ a, ZMod (p a)}

theorem num (hx : Coeff Γ x) : Num Γ (fun a => (x a).val) := hx

theorem put (hx : Coeff Γ x) : Word Γ (fun a => Codec.nat.put (x a).val) := hx.num.put

theorem congr (hx : Coeff Γ x) (e : ∀ a, x a = y a) : Coeff Γ y := funext e ▸ hx

theorem pull (hx : Coeff Γ x) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Coeff Δ (fun b => x (e b)) := hx.num.pull e r hr

theorem reindex (hx : Coeff Γ x) (e : β → α) :
    Coeff (Γ.reindex e) (fun b => x (e b)) := hx.num.reindex e

theorem lift (hx : Coeff Γ x) : Coeff Γ.bind (fun z => x z.1) := hx.num.lift

theorem liftFin (hx : Coeff Γ x) (n : α → ℕ) :
    Coeff (Γ.bindFin n) (fun z => x z.1) := hx.num.liftFin n

theorem residue (hm : Num Γ m) (hp : Num Γ p) : Num Γ (fun a => m a % p a) :=
  (hm.sub (hp.mul (First.Atom.Prime.divide hm hp))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

theorem cast (hm : Num Γ m) (hp : Num Γ p) :
    Coeff Γ (fun a => (m a : ZMod (p a))) :=
  (residue hm hp).congr fun _ => (ZMod.val_natCast ..).symm

theorem zero (Γ : Context α) (p : α → ℕ) : Coeff Γ (fun a => (0 : ZMod (p a))) :=
  (Num.const Γ 0).congr fun _ => ZMod.val_zero.symm

theorem one (hp : Num Γ p) : Coeff Γ (fun a => (1 : ZMod (p a))) :=
  (residue (Num.const Γ 1) hp).congr fun _ => (ZMod.val_one_eq_one_mod _).symm

theorem mul (hx : Coeff Γ x) (hy : Coeff Γ y) (hp : Num Γ p) :
    Coeff Γ (fun a => x a * y a) :=
  (residue (hx.num.mul hy.num) hp).congr fun _ => (ZMod.val_mul ..).symm

theorem iteEq (hm : Num Γ m) (hn : Num Γ n) (hx : Coeff Γ x) (hy : Coeff Γ y) :
    Coeff Γ (fun a => if m a = n a then x a else y a) :=
  (hm.iteEq hn hx.num hy.num).congr fun _ => by dsimp only; split <;> rfl

theorem iteLt (hm : Num Γ m) (hn : Num Γ n) (hx : Coeff Γ x) (hy : Coeff Γ y) :
    Coeff Γ (fun a => if m a < n a then x a else y a) :=
  (hm.iteLt hn hx.num hy.num).congr fun _ => by dsimp only; split <;> rfl

theorem iteLe (hm : Num Γ m) (hn : Num Γ n) (hx : Coeff Γ x) (hy : Coeff Γ y) :
    Coeff Γ (fun a => if m a ≤ n a then x a else y a) :=
  (hm.iteLe hn hx.num hy.num).congr fun _ => by dsimp only; split <;> rfl

variable [∀ a, Fact (p a).Prime]

theorem add (hx : Coeff Γ x) (hy : Coeff Γ y) (hp : Num Γ p) :
    Coeff Γ (fun a => x a + y a) :=
  (residue (hx.num.add hy.num) hp).congr fun _ => (ZMod.val_add ..).symm

theorem neg (hx : Coeff Γ x) (hp : Num Γ p) : Coeff Γ (fun a => -x a) :=
  (residue (hp.sub hx.num) hp).congr fun _ => (ZMod.neg_val' _).symm

theorem sub (hx : Coeff Γ x) (hy : Coeff Γ y) (hp : Num Γ p) :
    Coeff Γ (fun a => x a - y a) :=
  (hx.add (hy.neg hp) hp).congr fun _ => (sub_eq_add_neg ..).symm

end Coeff

end GI.RAM.Quartic
