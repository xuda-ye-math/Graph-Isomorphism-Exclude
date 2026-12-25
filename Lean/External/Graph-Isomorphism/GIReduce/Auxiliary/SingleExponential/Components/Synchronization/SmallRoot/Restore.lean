module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Passive
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Root
public import GITheory.Table.Closure

@[expose] public section

/-!
# Restoring the table of a failed row comparison

The tail alone determines the destination row. Use one reply for each
source and tail and select it in just that column of the table. Shift
back by the source representative after merging the selected replies.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch GI.Position.BudgetTest
open GI.Auxiliary.Normalization GI.Auxiliary.SingleExponential.Operators

namespace Passive

variable {G X : Type} [Group G] [Group X] {K : Subgroup G} (f : X →* G)
    (comm : ∀ z ∈ K, ∀ x, z * f x = f x * z)

open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

variable (l : List G) (D : Deck G) (tails : List G)
    (i j : D.Index) (r : Fin tails.length → Option (GeneratorCoset X))

def select (a : Fin tails.length) :=
  if D.action.act (deckBase D) (tails.get a) = j then r a else none

def packet (a : Fin tails.length) :=
  branch f l (tails.get a) (select D tails j r a)

def collect :=
  shorten groupMember (GeneratorCoset.merge (List.ofFn (packet f l D tails j r)))

def cell :=
  Result.shift (MulAut.conj (D.rep i)⁻¹).toMonoidHom (D.rep i)⁻¹ (collect f l D tails j r)

theorem short [Finite G] : Short (cell f l D tails i j r) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [List.length_map]
  exact shorten_limit _ groupMember_spec _ _ ha

private theorem closed (s : G) (S : Set G) (h : TernaryClosed S) :
    TernaryClosed {g | s⁻¹ * g ∈ S} := by
  intro a b c ha hb hc
  change s⁻¹ * (a*b⁻¹*c) ∈ S
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
    h (show s⁻¹*a ∈ S from ha) (show s⁻¹*b ∈ S from hb) (show s⁻¹*c ∈ S from hc)

variable [Finite G] (hl : listGroup l = K) (cover : Covers (K ⊔ f.range) tails)
    {T : Table G D.Index} (valid : Compatible D.action T)
    (ok : ∀ a, ∀ z ∈ K, ∀ x, (D.rep i)⁻¹ * (z * f x * tails.get a) ∈ T i j ↔
      D.action.act (deckBase D) (tails.get a) = j ∧ x ∈ answers (r a))

include hl comm cover valid ok in
theorem cell_exact : answers (cell f l D tails i j r) = T i j := by
  let S := {g | (D.rep i)⁻¹ * g ∈ T i j}
  have e (a : Fin tails.length) :
      answers (packet f l D tails j r a) = S ∩ RightSet (K ⊔ f.range) (tails.get a) := by
    apply Passive.exact f comm l hl
    intro z hz x
    change (D.rep i)⁻¹ * _ ∈ T i j ↔ _
    rw [ok a z hz,select]
    split
    · exact and_iff_right ‹_›
    exact iff_of_false (fun h => ‹¬_› h.1) id
  have a : answers (collect f l D tails j r) = S :=
    (Centers.merge tails cover (packet f l D tails j r) e groupMember groupMember_spec
      (closed _ _ (valid.ternary.entry i j))).exact
  rw [cell,Result.shift_exact,a]
  ext g
  rw [Set.mem_image]
  have step (x : G) : (MulAut.conj (D.rep i)⁻¹).toMonoidHom x * (D.rep i)⁻¹ =
      (D.rep i)⁻¹*x := by simp [mul_assoc]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [step]
    exact hx
  intro h
  exact ⟨D.rep i * g,by simpa only [Set.mem_ofPred_eq,inv_mul_cancel_left,S] using h,
    (step _).trans (inv_mul_cancel_left _ _)⟩

end Passive

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
