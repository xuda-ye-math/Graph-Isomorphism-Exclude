module

public import GIReduce.Algebra.Finite.Cost.Permutation.Membership
public import GITheory.Group.Maps.Normal

@[expose] public section

/-!
# Generator compression and conjugating a list

The membership test only sees the already compressed suffix. Faithfulness
bounds the length of every such suffix by the square of the degree.
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*}

def compress [One G] [Fintype X] (xs : List X) : List G → Plan G X (List G)
  | [] => .done []
  | g::s => (compress xs s).bind fun t =>
    (member xs t g).bind fun h => .done (if h then t else g::t)

def conjugate (g h : G) : Plan G X G :=
  (inv g).bind fun k => (mul g h).bind fun r => mul r k

def conjugates (s t : List G) : Plan G X (List G) :=
  (letters s).bind fun l =>
  (gather (fun g => collect (conjugate g) t) l).bind fun r => .done (t ++ r)

def compressionRate (d b : ℕ) := memberUnits d b (d*d)
def conjugateUnits (a k : ℕ) := a+(2*a)*(k*3)

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    {a b k : ℕ}

theorem conjugate_spec (g h : G) :
    Computes ρ (conjugate g h) (g*h*g⁻¹) 3 := by
  refine (Computes.inv ρ g).bind (b := 2) ?_
  refine (Computes.mul ρ g h).bind (b := 1) ?_
  exact Computes.mul ρ _ _

theorem conjugates_spec (s t : List G) (ha : s.length ≤ a) (hk : t.length ≤ k) :
    Computes ρ (conjugates s t) (NormalList.expand s t) (conjugateUnits a k) := by
  refine ((letters_spec ρ s).relax ha).bind ?_
  refine ((gather_spec (fun g => collect_spec (conjugate_spec ρ g) t)
    (Sift.letters s)).thenRet (t ++ ·)).relax ?_
  rw [Sift.letters_length]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_right _ hk)

variable [Fintype X] (hf : Function.Injective ρ.toPerm) (xs : List X)
    (hx : ∀ x, x ∈ xs)

include hf hx in
theorem compressed (s : List G) :
    (compressWith (Sift.fastMember ρ xs) s).length ≤ Fintype.card X * Fintype.card X := by
  simpa only [Nat.card_eq_fintype_card] using (Sift.fastCompress_correct ρ hf xs hx s).2

include hf hx in
theorem compress_spec (hb : xs.length ≤ b) (s : List G) :
    Computes ρ (compress xs s) (compressWith (Sift.fastMember ρ xs) s)
      (s.length*compressionRate (Fintype.card X) b) := by
  induction s with
  | nil => exact Computes.ret _ _ _
  | cons g s ih =>
    rw [compress,compressWith,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    exact (member_spec ρ xs hb _ (compressed ρ hf xs hx s) g).thenRet
      (fun e => if e then compressWith (Sift.fastMember ρ xs) s
                else g::compressWith (Sift.fastMember ρ xs) s)

end GI.FiniteAlgebra.PermutationProgram
