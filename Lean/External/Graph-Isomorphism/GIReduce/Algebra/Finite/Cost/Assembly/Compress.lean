module

public import GIReduce.Algebra.Finite.Cost.Permutation.Compress
public import GIReduce.Algebra.Finite.Cost.Bounds.Schedule

@[expose] public section

/-!
# Compressing a returned transporter

A failed transporter consumes no group operation. A successful one
uses the membership-based compression of its actual generator list.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Assembly

open PermutationProgram

variable {G P : Type*}

def Sized (k : ℕ) (a : Option (GeneratorCoset G)) : Prop :=
  ∀ z, a = some z → z.generators.length ≤ k

theorem of_small [Fintype P] {a : Option (GeneratorCoset G)} (ha : SmallAnswer P a) :
    Sized (Fintype.card P * Fintype.card P) a := by
  rw [← Nat.card_eq_fintype_card]
  exact ha

def finish [Fintype P] [One G] (xs : List P) : Option (GeneratorCoset G) →
    Plan G P (Option (GeneratorCoset G))
  | none => .done none
  | some z => (compress xs z.generators).bind fun s => .done (some ⟨s,z.rep⟩)

variable [Group G] [Fintype P] [DecidableEq G] [DecidableEq P] (ρ : RightAction G P)
    (hf : Function.Injective ρ.toPerm) (xs : List P) (hx : ∀ x, x ∈ xs)
    {b k : ℕ} (hb : xs.length ≤ b)

def compressedAnswer (a : Option (GeneratorCoset G)) :=
  a.map fun z => (⟨compressWith (Sift.fastMember ρ xs) z.generators,z.rep⟩ : GeneratorCoset G)

include hf hx hb

theorem finish_spec (a : Option (GeneratorCoset G)) (ha : Sized k a) :
    Computes ρ (finish xs a) (compressedAnswer ρ xs a) (k*compressionRate (Fintype.card P) b) := by
  cases a with
  | none => exact Computes.ret _ _ _
  | some z =>
    exact ((compress_spec ρ hf xs hx hb z.generators).thenRet
      (fun s => some (⟨s,z.rep⟩ : GeneratorCoset G))).relax (Nat.mul_le_mul_right _ (ha z rfl))

theorem shorten_spec {S : Set G} {extra budget : ℕ} (r : Result S extra budget)
    (ha : Sized k r.answer) :
    Computes ρ (finish xs r.answer) (r.shorten ρ xs hf hx).answer
      (k*compressionRate (Fintype.card P) b) :=
  finish_spec ρ hf xs hx hb r.answer ha

end GI.FiniteAlgebra.Dispatch.Cost.Assembly
