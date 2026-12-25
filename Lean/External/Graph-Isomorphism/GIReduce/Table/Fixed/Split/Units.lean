module

public import GIReduce.Table.Fixed.Split.Atom

@[expose] public section

/-!
# Local charges for normal closure and quotient traversal

One elementary operation is priced at the given packet power. Count
the initial generator compression and every pass of normal closure at
the largest intermediate list length. Include the membership tests on
the upper list. For a quotient traversal pay for a full comparison scan
on every expanded list, followed by testing all representatives.
-/

namespace GI.Tables.Fixed

variable {d k : ℕ}

namespace SplitWork

def working (b : ℕ) := b ^ 2 + 2 * b ^ 2 * b ^ 2 + 1

def probe (b : ℕ) := (b ^ 2 + 1) * working b + b ^ 2 + 6

def initial (b len : ℕ) := (len + 5) * probe b

def enumeration (b m len : ℕ) := Bounded.reserve m len + m * probe b

def reserve (b m len t : ℕ) := initial b t + enumeration b m len

end SplitWork

namespace Node

open SplitWork

variable {x : ImageTask d k} (B U : Node x)

theorem grow_input (g : x.P) : (g :: B.gens).length ≤ working x.b :=
  Nat.add_le_add_right (B.length.trans (Nat.le_add_right _ _)) _

theorem grow_pass (g : x.P) (i : ℕ) :
    (NormalList.expand x.gens (NormalList.stages (RightAction.ofPerm x.P.subtype)
      (List.finRange x.b) x.gens (g :: B.gens) i)).length ≤ working x.b := by
  have he := NormalList.working_length_le (RightAction.ofPerm x.P.subtype)
    (List.finRange x.b) x.gens (g :: B.gens)
    (by rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective) List.mem_finRange i
  rw [Nat.card_fin] at he
  rw [working, Nat.pow_two]
  have hg := x.length
  rw [Nat.pow_two] at hg
  exact he.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hg)) _).trans (Nat.le_add_right _ _))

theorem quotient_scan (h : B.group ≤ U.group) (i : ℕ) :
    letI := B.membership
    ((Sift.expand U.gens (Transversal.list B.group U.gens i)).length + 1) ^ 2 ≤
      Bounded.scan (B.width U) U.gens.length := by
  let _ := B.membership
  have he := Transversal.list_length (B := B.group) U.gens U.generated i
  rw [← B.width_exact U h] at he
  rw [Sift.expand_length, Bounded.scan]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _) _

def baseFee (e : ℕ) := initial x.b U.seeds.length * x.N ^ e

def enumFee (e : ℕ) :=
  enumeration x.b (B.width U) U.gens.length * x.N ^ e

theorem combined (e : ℕ) :
    U.baseFee e + B.enumFee U e =
      reserve x.b (B.width U) U.gens.length U.seeds.length * x.N ^ e := by
  rw [baseFee, enumFee, reserve, Nat.add_mul]

end Node

end GI.Tables.Fixed
