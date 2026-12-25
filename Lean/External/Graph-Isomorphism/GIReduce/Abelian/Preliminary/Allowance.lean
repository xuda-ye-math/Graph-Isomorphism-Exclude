module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Stage
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Groups
public import GITheory.Abelian.Preliminary.Charges

@[expose] public section

/-!
# Service-independent ledgers for the actual preliminary scripts

The ordinary and equation calls in the list are charged separately.
The matching service incurs no mixed recursive visit. This accounting
applies before any correctness assumption on the service.
-/

namespace GI.Abelian.Preliminary.Stage

open GI.Tasks GI.Height Subgroup

variable {H P U : Type} {l : List (Stage H P U)}

def ordinaryCharge (a : ℕ) : Stage H P U → ℕ
  | .ordinary _ => a
  | _ => 0

def equationCharge (b : ℕ) : Stage H P U → ℕ
  | .centers _ => b
  | _ => 0

theorem Schedule.bounds (s : Schedule l) (a b : ℕ) :
    (l.map (ordinaryCharge a)).sum ≤ a ∧ (l.map (equationCharge b)).sum ≤ b := by
  cases s <;> simp [ordinaryCharge,equationCharge]

theorem Schedule.length (s : Schedule l) : l.length ≤ 3 := by
  cases s <;> simp

theorem Schedule.fourth (s : Schedule l) {a b m : ℕ} {J : Type*}
    (children : Stage H P U → List J) (cost : J → ℝ)
    (bound : ∀ i ∈ l, ((children i).map cost).sum ≤
      (ordinaryCharge a i : ℝ)^4 + 32 * (equationCharge b i : ℝ)^4)
    (ha : a ≤ GI.CFSG.Scale.ledger*m) (hb : b ≤ m) :
    ((l.flatMap children).map cost).sum ≤ 2^GI.CFSG.Scale.branchBits * (m : ℝ)^4 := by
  apply Branch.grouped_fourth l children cost (ordinaryCharge a) (equationCharge b) bound
  · exact_mod_cast ((s.bounds a b).1.trans ha)
  · have he := (s.bounds a b).2.trans hb
    exact_mod_cast he.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2048))

variable {I : Type*} [Fintype I] {K : I → Type} [∀ i, Group (K i)]
    [∀ i, Finite (K i)] {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] {v : I → ℕ}

theorem Schedule.exceptional (s : Schedule l) (h : Charges v E) {a : ℕ}
    (ha : a ≤ 2 * total (fun i => mass (K i ⧸ E i))) {J : Type*}
    (children : Stage H P U → List J) (cost : J → ℝ)
    (bound : ∀ i ∈ l, ((children i).map cost).sum ≤
      (ordinaryCharge a i : ℝ)^4 +
      32 * (equationCharge (total (fun j => Nat.clog 2 (Nat.card (center (E j))))) i : ℝ)^4) :
    ((l.flatMap children).map cost).sum ≤ 2^GI.CFSG.Scale.branchBits * (total v : ℝ)^4 :=
  s.fourth children cost bound (ha.trans h.ordinary) h.center

theorem Schedule.allowance (s : Schedule l) (B : Branch) (x : B.Node)
    (label : (B.label x).kind = .preliminary) (size : B.mass x = (total v : ℝ))
    {a b : ℕ} (ha : a ≤ GI.CFSG.Scale.ledger * total v) (hb : b ≤ total v)
    (children : Stage H P U → List (B.Child x))
    (bound : ∀ i ∈ l, ((children i).map (fun j => B.mass (B.next x j)^4)).sum ≤
      (ordinaryCharge a i : ℝ)^4 + 32 * (equationCharge b i : ℝ)^4) :
    B.Allowance x (l.flatMap children) := by
  rw [Branch.Allowance,label,ite_eq_right (by decide),size]
  exact s.fourth children _ bound ha hb

end GI.Abelian.Preliminary.Stage
