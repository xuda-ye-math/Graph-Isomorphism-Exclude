module

public import GITheory.Group.Geck.Opposite

@[expose] public section

/-!
# Opposite long-root transformations

The only surviving quadratic term carries the opposite root
coordinate to the distinguished root. Every cubic term vanishes.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (i : b.support) (E : Type*) [Field E]
open Matrix
open scoped Classical
variable [Fintype ι] [P.IsReduced]
variable {E}
variable {i} (h : Long P i)
include h

theorem long_second (x : Index b → E) (k : ι) :
    second i x (.inr k) = if k = i.val then x (.inr (P.reflectionPerm i i)) else 0 := by
  rw [second,h.bot_eq k]
  split
  · rfl
  · split <;> simp [Nat.choose]

theorem long_third (x : Index b → E) : third i x = 0 := by
  funext k
  cases k with
  | inl => rfl
  | inr k =>
    rw [third,h.bot_eq k]
    split <;> simp [Nat.choose]

theorem negative_second (x : Index b → E) (k : ι) :
    flip b E (second i (flip b E x)) (.inr k) =
      if k = P.reflectionPerm i i then x (.inr i) else 0 := by
  have hs : P.reflectionPerm k k = i.val ↔ k = P.reflectionPerm i i := by
    let _ := P.indexNeg
    change -k = i.val ↔ k = -i.val
    constructor
    · intro hh; rw [← hh,neg_neg]
    · intro hh; rw [hh,neg_neg]
  have hneg : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i.val :=
    P.indexNeg.neg_neg i
  rw [flip_right,long_second h,flip_right,hneg,hs]

theorem positive_right (a : E) (x : Index b → E) (k : ι) :
    positive i a x (.inr k) =
      x (.inr k) + a * (
        (if k = i.val then 2*x (.inl i) + cartan i E (read i x).2.1 else 0) +
        (if P.pairing k i = 1 then x (.inr (P.reflectionPerm i k)) else 0)) +
      a^2 * (if k = i.val then x (.inr (P.reflectionPerm i i)) else 0) := by
  simp [expansion,long_third h,long_second h,raise_right h]

theorem negative_right (a : E) (x : Index b → E) (k : ι) :
    negative i a x (.inr k) =
      x (.inr k) + a * (
        (if k = P.reflectionPerm i i then 2*x (.inl i) + cartan i E (read i x).2.1 else 0) +
        (if P.pairing k i = -1 then x (.inr (P.reflectionPerm i k)) else 0)) +
      a^2 * (if k = P.reflectionPerm i i then x (.inr i) else 0) := by
  simp [negative_expansion,long_third h,negative_second h,lower_right h]

omit h in
theorem positive_left (a : E) (x : Index b → E) (j : b.support) :
    positive i a x (.inl j) =
      x (.inl j) + a * (if j = i then x (.inr (P.reflectionPerm i i)) else 0) := by
  simp [expansion,raise_left,second,third]

omit h in
theorem negative_left (a : E) (x : Index b → E) (j : b.support) :
    negative i a x (.inl j) =
      x (.inl j) + a * (if j = i then x (.inr i) else 0) := by
  simp [negative_expansion,lower_left,flip_left,second,third]

end GI.Geck
end
