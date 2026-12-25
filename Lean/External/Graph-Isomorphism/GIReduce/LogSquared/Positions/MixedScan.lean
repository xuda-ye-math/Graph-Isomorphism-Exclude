module

public import GIReduce.LogSquared.Positions.MixedList

@[expose] public section

/-!
# One solvable list and every required right representative for the mixed join
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

variable {G X U I P : Type} [Group G] [Group U] [DecidableEq G] [DecidableEq X]
    [Fintype P] [DecidableEq P] (A : Named G I)
    [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)]
    (f : G →* Wreath U X) (R : GI.Service.Domain G P)
    (a : X → P) (ha : ∀ x, (slots f).idle x = R.ρ.stabilizer (a x))
    (xs : List X) (hx : ∀ x, x ∈ xs) (l : List G) (hl : listGroup l = ⊤)
    [Fintype I]
    (B : A.Catalogue) (r s : ℕ)

open GI.LogSquared.Coordinates
variable [Fintype X]

def full := join A f r s ⊔ listGroup (Selection.pick R l)
def reduced := R.reduce (generators A f R a ha xs hx l hl B r s ++ Selection.pick R l)

theorem reduced_eq :
    listGroup (reduced A f R a ha xs hx l hl B r s) = full A f R l r s := by
  rw [reduced,R.reduce_eq,listGroup_append,generated,full]

theorem member (x : G) :
    R.member (reduced A f R a ha xs hx l hl B r s) x = true ↔ x ∈ full A f R l r s := by
  rw [R.member_iff,reduced_eq]

variable {D : Type} [Fintype D] (L : Named G D)

def representatives :=
  tails (full A f R l r s) (R.member (reduced A f R a ha xs hx l hl B r s))
    (member A f R a ha xs hx l hl B r s) l (2^(bill A L X))

variable [∀ i, Finite (A.E i)] [∀ i, Finite (L.E i)] (main : CFSG)
    (hr : 1 < r) (hs : 0 < s) (hw : ∀ i, A.width i ≤ r) (h : Control L f s)
include main hr hs hw h

theorem scan :
    Group.IsSolvable (listGroup (Selection.pick R l)) ∧
    (Selection.pick R l).length ≤ Fintype.card P^2 ∧
    (reduced A f R a ha xs hx l hl B r s).length ≤ Fintype.card P^2 ∧
    RightCosets.Output (full A f R l r s) (representatives A f R a ha xs hx l hl B r s L)
      (reduced A f R a ha xs hx l hl B r s) ∧
    (representatives A f R a ha xs hx l hl B r s L).length ≤ 2^(bill A L X) := by
  have : Finite G := Finite.of_injective _ R.faithful
  let K := join A f r s
  obtain ⟨c⟩ := CompositionChain.exists_for (G ⧸ K)
  have hg := quotient A L f main hr hs hw h (QuotientGroup.mk'_surjective K)
    (by rw [QuotientGroup.ker_mk']) c
  have hsel := Selection.uniform R l hl
  have hi : (full A f R l r s).index ≤ 2^(bill A L X) := (hsel.2.2 K c).trans hg
  have ht := RightCosets.output (full A f R l r s) _ (member A f R a ha xs hx l hl B r s) l _ hl hi
  exact ⟨hsel.1,hsel.2.1,R.reduce_bound _,
    ⟨ht.covers,ht.distinct,reduced_eq A f R a ha xs hx l hl B r s⟩,
    (RightCosets.count _ ht.distinct ht.covers).le.trans hi⟩

end Mixed
end GI.LogSquared.Positions
end

