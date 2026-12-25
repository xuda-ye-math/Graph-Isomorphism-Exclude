module

public import GIReduce.Algebra.Finite.Cost.Transition.Rates

@[expose] public section

/-!
# Uniform allowance for action evaluation

Give every previous request enough credit for one complete action
evaluation at a frame of the reserved size. Charge the additional
coset transitions separately. This is a request ledger. It does
not bound bit-level storage or representation conversion.
-/

set_option Elab.async false
set_option backward.proofsInPublic true
namespace GI.FiniteAlgebra.Dispatch.Cost.Transition

open Power

universe u v w
variable {p : ℕ} {P : Type w} [Fintype P]

def weighted (a b : ℕ) (c : Capacity P) := a * scale c.b c.g ^ 35 + b

def ceiling (p a : ℕ) (c : Capacity P) :=
  weighted (a * combinedLimit p c) (a * extra c.b c.g) c

theorem weighted_le {a b u : ℕ} {c : Capacity P}
    (ha : a ≤ u * combinedLimit p c) (hb : b ≤ u * extra c.b c.g) :
    weighted a b c ≤ ceiling p u c :=
  Nat.add_le_add (Nat.mul_le_mul_right _ ha) hb

section
variable {B : Base}
@[instance_reducible, local instance] def boundSixteen : Bound B 16 1 := Power.small B.large

@[instance_reducible, local instance] def credit {p a l m n k j t : ℕ} {c : Capacity P}
    [Bound B p l] [Bound B a m] [Bound B (Fintype.card P) n]
    [Bound B c.b k] [Bound B c.g j] [Bound B (branchCap c.b) t] :=
  show Bound B (ceiling p a c) _ from by
    unfold ceiling weighted extra child shift scale
    infer_instance

set_option exponentiation.threshold 4096

theorem affine_power {n b l g A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A) (hd : Fintype.card P ≤ A)
    (hn : n ≤ A) (hw : b ≤ A) (ht : l ≤ A) (hg : g ≤ A) :
    ceiling p ((n+1)^30 * (4*n+2)) (reserve P b l g 0 0 (4*n+2)) ≤ A^2055 := by
  let B : Base := ⟨A,ha⟩
  let _ := Power.small (B := B) hp
  let _ := Power.small (B := B) hd
  let _ := Power.small (B := B) hn
  let _ := Power.small (B := B) hw
  let _ := Power.small (B := B) ht
  let _ := Power.small (B := B) hg
  exact (inferInstance : Bound B (ceiling p ((n+1)^30 * (4*n+2))
    (reserve P b l g 0 0 (4*n+2))) 2055).bound

theorem rows_power {n b l g r t A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A)
    (hd : Fintype.card P ≤ A) (hn : n ≤ A) (hw : b ≤ A) (ht : l ≤ A) (hg : g ≤ A)
    (hr : r ≤ A) (hs : t ≤ A) :
    ceiling p (leaves n * height n) (reserve P b l g r t (height n)) ≤ A^2266 := by
  let B : Base := ⟨A,ha⟩
  let _ := Power.small (B := B) hp
  let _ := Power.small (B := B) hd
  let _ := Power.small (B := B) hn
  let _ := Power.small (B := B) hw
  let _ := Power.small (B := B) ht
  let _ := Power.small (B := B) hg
  let _ := Power.small (B := B) hr
  let _ := Power.small (B := B) hs
  exact (inferInstance : Bound B (ceiling p (leaves n * height n)
      (reserve P b l g r t (height n))) 2266).bound

end

end GI.FiniteAlgebra.Dispatch.Cost.Transition
