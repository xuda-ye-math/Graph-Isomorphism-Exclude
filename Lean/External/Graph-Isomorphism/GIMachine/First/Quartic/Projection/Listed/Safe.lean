module

public import GIMachine.First.Quartic.Projection.Listed.Machine
public import GIReduce.Bound.Quartic.Inflation.Transport.Core

@[expose] public section

/-!
# Valid inputs of a supplied comparison

The right comparison runs only when the left one succeeds, on the
coset returned by the left. This lets a caller use a comparison with
a precondition that holds on the reachable inputs alone.
-/

namespace GI.RAM.QuarticProjection.Listed.Model

open GI.Position GI.Position.Equalizer

variable (M : Model)

abbrev Accept := Fin M.q → M.Pair → Prop

def call (L : M.Leaf) := customCompute M.w L (member M.R)

def custom (L : M.Leaf) (p : M.Pair) := M.call L M.q Finset.univ p

theorem member_eq (test : List (M.S × M.S) → M.S × M.S → Bool)
    (ok : MembershipSpec test) : member M.R = test := by
  funext s x
  exact Bool.eq_iff_iff.mpr ((member_spec M.R s x).trans (ok s x).symm)

theorem custom_single (p : M.Pair) : M.custom M.single p = M.run p := by
  unfold custom call run Model.compute
  rw [compute_eq_customCompute]
  rfl

def Safe (L : M.Leaf) (P : M.Accept) : ℕ → M.SetOfSlots → M.Pair → Prop
  | 0, _, _ => True
  | n+1, I, p =>
    if I.card = 0 then True
    else if h : I.card = 1 then
      P (Tables.Subset.Domain.single I h) (M.compact p)
    else
      let J := M.half I
      ∀ b ∈ M.spread J (M.compact p), Safe L P n J b ∧
        ∀ c, (M.call L n J b).answer = some c → Safe L P n (I \ J) c

theorem safe_all (L : M.Leaf) (n : ℕ) (I : M.SetOfSlots) (p : M.Pair) :
    M.Safe L (fun _ _ => True) n I p := by
  induction n generalizing I p with
  | zero => trivial
  | succ n ih =>
    rw [Safe]
    split
    · trivial
    split
    · trivial
    exact fun b _ => ⟨ih _ b,fun c _ => ih _ c⟩

end GI.RAM.QuarticProjection.Listed.Model
