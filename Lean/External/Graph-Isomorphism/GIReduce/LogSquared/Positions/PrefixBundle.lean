module

public import GIReduce.LogSquared.Positions.PrefixChild

@[expose] public section

/-!
# One span reply followed only by the reached light comparisons
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
variable [Fintype ι] {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) {r : ℕ}
    (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤) (h : LinearLayout A w u r p)
    (t : (globalHeavy D).Frame × Option (Heavy A w u))

open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms pointType


variable (out : SpanAnswer D η R x y z B J q)

omit [Fintype ι] in
theorem answer_success (c : GeneratorCoset (batch D B.val)) (he : out.answer = some c) :
    c.solutions = spanRequest D η R x y z B J q := by
  have hs := out.sound
  rw [he] at hs
  exact hs

abbrev AfterSpan :=
  ∀ c, ∀ he : out.answer = some c,
    let ht := answer_success D η R x y z B J q out c he
    Requests D η R x y E z B J q (pivotOf D η R x y z B J q c ht) hc
      (spanList D η R x y z B J q c ht) (span_top D η R x y z B J q c ht)

structure Bundle where
  span : SpanAnswer D η R x y z B J q
  children : AfterSpan D η R x y E z B J q hc span

variable (t₀ : Bundle D η R x y E z B J q hc)

def unpack : Supply D η R x y z B J q :=
  match he : t₀.span.answer with
  | none => none
  | some c =>
    let ht := answer_success D η R x y z B J q t₀.span c he
    let a := pivotOf D η R x y z B J q c ht
    let l := spanList D η R x y z B J q c ht
    let hl := span_top D η R x y z B J q c ht
    some ⟨a,l,hl,providedReply D η R x y E z B J q a hc l hl (t₀.children c he)⟩

theorem unpack_supplies :
    Supplies D η R x y E z B J q hc (unpack D η R x y E z B J q hc t₀) := by
  unfold unpack
  split
  next he =>
    have hs := t₀.span.sound
    rw [he] at hs
    change aligners D η R x y z B J q = ∅
    rw [← spanRequest_eq]
    exact hs.symm
  next c he =>
    exact providedReply_exact D η R x y E z B J q _ hc _ _ (t₀.children c he)

end Chart

end Mixed
end GI.LogSquared.Positions
end

