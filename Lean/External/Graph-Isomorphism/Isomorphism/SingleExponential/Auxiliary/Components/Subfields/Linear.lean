module

public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Table
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Select
public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Solver

@[expose] public section

/-!
# Complete subfield-linearization reduction and physical dispatch

Given a transitive demand `A` whose common single-leaf tests fail, we:
1. Check whether the first leaf kernel's center closure is proper; if so,
   enlarge every leaf kernel to its center closure (`enlargeDemand`).
2. Otherwise, test all ordered same-center leaf pairs on the identity target
   and generator sources. If every pair passes, pass to the orbit demand
   `deckDemand` of the first same-center pair with unequal kernels.
3. If some pair fails, construct the `H''`-coset pair comparison table on its
   orbit and invoke `SmallTable.Solver` to return a `Nonfull q.goal`.

All three branches are replayed physically as a `LinearDispatched` decision tree
from `Listed Γ q d A` and the single-exponential budget `2 ^ |X|`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] (q : Comparison p G X W)

/-- Outcome of the subfield-linearization reduction on a demand `A` at side `d`. -/
inductive LinearStep (d : Hand) (A : q.DemandAt d)
  | cut (u : Nonfull q.goal)
  | selected (B : q.DemandAt d) (lin : B.Linear) (count : B.n ≤ A.n ^ 2) (size : B.size = A.size)

open scoped Classical in
/-- Subfield-linearization reduction taking a non-common demand `A` either to a
`Nonfull q.goal` restriction or to a center-closed (`Linear`) demand `B` with
`B.n ≤ A.n ^ 2` and `B.size = A.size`. -/
def linear [DecidableEq G] [Finite G] (d : Hand) (A : q.DemandAt d)
    (S : SmallTable.Solver) (f : ¬ Common.Successful A.rules q.gens) :
    q.LinearStep d A :=
  let := q.semisimple d
  if htop : centerClosure (A.rules.K A.first) = ⊤ then
    have hspan : ∀ z, centerClosure (A.rules.K z) = ⊤ := fun z =>
      (centerClosure_eq_top_iff_of_trans A.rules A.trans A.first z).mp htop
    if hall : AllPairsPass A q.gens then
      let p₀ := unequalPair A q.gens hall f
      .selected
        (deckDemand A (q.localBasis d) q.gens q.top hspan hall p₀ (unequalPair_ne A q.gens hall f))
        (deckDemand_linear A (q.localBasis d) q.gens q.top hspan hall p₀
          (unequalPair_ne A q.gens hall f))
        (deckDemand_n_le_sq A (q.localBasis d) q.gens q.top hspan hall p₀
          (unequalPair_ne A q.gens hall f))
        (deckDemand_size A (q.localBasis d) q.gens q.top hspan hall p₀
          (unequalPair_ne A q.gens hall f))
    else
      let p₀ := failingPair A q.gens hall
      .cut (Subfields.pairTableCut q A p₀ hspan S (failingPair_fails A q.gens hall))
  else
    .selected
      (enlargeDemand A htop)
      (enlargeDemand_linear A htop)
      (enlargeDemand_n_le_sq A htop)
      (enlargeDemand_size A htop)

/-- Specialization of `Comparison.linear` to the built-in `SmallTable.solver`. -/
def linearSolved [DecidableEq G] [Finite G] (d : Hand) (A : q.DemandAt d)
    (f : ¬ Common.Successful A.rules q.gens) : q.LinearStep d A :=
  q.linear d A SmallTable.solver f

end Comparison

section Dispatch

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, (q i).DemandAt d}

/-- Physical elimination tree for `Comparison.LinearStep`: branches only on
observable bits and terminates either with a visible `Nonfull q.goal` reply or
with a `Listed` center-closed demand `B` satisfying `B.n ≤ A.n ^ 2` and
`B.size = A.size`. -/
def LinearDispatched (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (d : Hand) (A : ∀ i, (q i).DemandAt d)
    (z : ∀ i, (q i).LinearStep d (A i)) : Prop :=
  ∀ Q : ∀ {β : Type}, (β → α) → Prop,
    (∀ {β : Type} (g : β → α) (P : β → Prop), Num (Γ.reindex g) (fun i => bit (P i)) →
      Q (g ∘ (@Subtype.val β P)) → Q (g ∘ (@Subtype.val β fun i => ¬P i)) → Q g) →
    (∀ {β : Type} (g : β → α) (x : ∀ i, Nonfull (q (g i)).goal),
      (∀ i, z (g i) = .cut (x i)) →
      Word (Γ.reindex g) (fun i => Solvable.reply (q (g i)).u (x i).answer) → Q g) →
    (∀ {β : Type} (g : β → α) (B : ∀ i, (q (g i)).DemandAt d)
        (lin : ∀ i, (B i).Linear)
        (count : ∀ i, (B i).n ≤ (A (g i)).n ^ 2)
        (size : ∀ i, (B i).size = (A (g i)).size),
      (∀ i, z (g i) = .selected (B i) (lin i) (count i) (size i)) →
      Listed (Γ.reindex g) (fun i => q (g i)) d B → Q g) →
    Q id

namespace LinearDispatched

variable {z t : ∀ i, (q i).LinearStep d (A i)}

theorem congr (h : LinearDispatched Γ q d A z) (e : ∀ i, z i = t i) :
    LinearDispatched Γ q d A t :=
  funext e ▸ h

theorem cut (x : ∀ i, Nonfull (q i).goal)
    (h : Word Γ (fun i => Solvable.reply (q i).u (x i).answer)) :
    LinearDispatched Γ q d A (fun i => .cut (x i)) :=
  fun _ _ r _ => r id x (fun _ => rfl) h

theorem selected (B : ∀ i, (q i).DemandAt d)
    (lin : ∀ i, (B i).Linear)
    (count : ∀ i, (B i).n ≤ (A i).n ^ 2)
    (size : ∀ i, (B i).size = (A i).size)
    (k : Listed Γ q d B) :
    LinearDispatched Γ q d A (fun i => .selected (B i) (lin i) (count i) (size i)) :=
  fun _ _ _ r => r id B lin count size (fun _ => rfl) k

theorem branch (P : α → Prop) (h : Num Γ (fun i => bit (P i)))
    (left : LinearDispatched (Γ.reindex (@Subtype.val α P))
      (fun i => q i.val) d (fun i => A i.val) (fun i => z i.val))
    (right : LinearDispatched (Γ.reindex (@Subtype.val α fun i => ¬P i))
      (fun i => q i.val) d (fun i => A i.val) (fun i => z i.val)) :
    LinearDispatched Γ q d A z := by
  intro Q split reject success
  have sub (P' : α → Prop)
      (k : LinearDispatched (Γ.reindex (@Subtype.val α P'))
        (fun i => q i.val) d (fun i => A i.val) (fun i => z i.val)) :
      Q (@Subtype.val α P') := by
    let e := @Subtype.val α P'
    exact k (fun g => Q (e ∘ g)) (fun g => split (e ∘ g))
      (fun g => reject (e ∘ g)) (fun g => success (e ∘ g))
  exact split id P h (sub _ left) (sub _ right)

end LinearDispatched

namespace Listed

/-- Physical RAM replay of `Comparison.linear` from a displayed demand `Listed Γ q d A`
and the single-exponential budget `2 ^ |X|`. -/
theorem linear [∀ i, DecidableEq (G i)] [∀ i, Finite (G i)]
    (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (S : SmallTable.Solver)
    (f : ∀ i, ¬ Common.Successful (A i).rules (q i).gens) :
    LinearDispatched Γ q d A (fun i => (q i).linear d (A i) S (f i)) := by
  apply LinearDispatched.branch
    (fun i => centerClosure ((A i).rules.K (A i).first) = ⊤)
    (Subfields.firstCenterClosureTop h)
  · let e₁ := @Subtype.val α (fun i => centerClosure ((A i).rules.K (A i).first) = ⊤)
    have h₁ := h.reindex e₁
    have hb₁ := hb.reindex e₁
    apply LinearDispatched.branch
      (fun i => AllPairsPass (A (e₁ i)) (q (e₁ i)).gens)
      (Subfields.allPairsPassBit h₁)
    · let e₂ := @Subtype.val _ (fun i => AllPairsPass (A (e₁ i)) (q (e₁ i)).gens)
      have h₂ := h₁.reindex e₂
      let hspan : ∀ i z, centerClosure ((A (e₁ (e₂ i))).rules.K z) = ⊤ := fun i z =>
        (centerClosure_eq_top_iff_of_trans (A (e₁ (e₂ i))).rules (A (e₁ (e₂ i))).trans
          (A (e₁ (e₂ i))).first z).mp (e₂ i).property
      let hall : ∀ i, AllPairsPass (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens := fun i => i.property
      let f₂ : ∀ i, ¬ Common.Successful (A (e₁ (e₂ i))).rules (q (e₁ (e₂ i))).gens :=
        fun i => f (e₁ (e₂ i))
      let p₀ : ∀ i, SameCenter (A (e₁ (e₂ i))).c :=
        fun i => unequalPair (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (hall i) (f₂ i)
      let hne : ∀ i, (A (e₁ (e₂ i))).rules.K (p₀ i).1.1 ≠
          castSubalgebra (p₀ i).2.symm ((A (e₁ (e₂ i))).rules.K (p₀ i).1.2) :=
        fun i => unequalPair_ne (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (hall i) (f₂ i)
      have hslot := Subfields.unequalSlotNum h₂ hall f₂
      obtain ⟨hc1, hc2⟩ := View.split (m := fun i => (A (e₁ (e₂ i))).n)
        (fun i => unequalSlot (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (hall i) (f₂ i))
        h₂.action.count hslot
      let _ : ∀ i, IsSemisimpleRing ((q (e₁ (e₂ i))).side d).coeff :=
        fun i => (q (e₁ (e₂ i))).semisimple d
      have hlisted := Subfields.listedDeckDemand h₂ hspan hall p₀ hc1 hc2 hne
      refine (LinearDispatched.selected
        (fun i => deckDemand (A (e₁ (e₂ i))) ((q (e₁ (e₂ i))).localBasis d)
          (q (e₁ (e₂ i))).gens (q (e₁ (e₂ i))).top (hspan i) (hall i) (p₀ i) (hne i))
        (fun i => deckDemand_linear _ _ _ _ (hspan i) (hall i) (p₀ i) (hne i))
        (fun i => deckDemand_n_le_sq _ _ _ _ (hspan i) (hall i) (p₀ i) (hne i))
        (fun i => deckDemand_size _ _ _ _ (hspan i) (hall i) (p₀ i) (hne i))
        hlisted).congr fun i => ?_
      dsimp only [Comparison.linear]
      rw [dite_eq_left (e₂ i).property, dite_eq_left i.property]
    · let e₂ := @Subtype.val _ (fun i => ¬ AllPairsPass (A (e₁ i)) (q (e₁ i)).gens)
      have h₂ := h₁.reindex e₂
      have hb₂ := hb₁.reindex e₂
      let hspan : ∀ i z, centerClosure ((A (e₁ (e₂ i))).rules.K z) = ⊤ := fun i z =>
        (centerClosure_eq_top_iff_of_trans (A (e₁ (e₂ i))).rules (A (e₁ (e₂ i))).trans
          (A (e₁ (e₂ i))).first z).mp (e₂ i).property
      let hfail : ∀ i, ¬ AllPairsPass (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens := fun i => i.property
      let p₀ : ∀ i, SameCenter (A (e₁ (e₂ i))).c :=
        fun i => failingPair (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (hfail i)
      let hpf : ∀ i, ¬ (pairTarget (A (e₁ (e₂ i))).rules (p₀ i) 1).Nonempty ∨
          ∃ g ∈ (q (e₁ (e₂ i))).gens, ¬ (pairSource (A (e₁ (e₂ i))).rules (p₀ i) g).Nonempty :=
        fun i => failingPair_fails (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (hfail i)
      have hslot := Subfields.failingSlotNum h₂ hfail
      obtain ⟨hc1, hc2⟩ := View.split (m := fun i => (A (e₁ (e₂ i))).n)
        (fun i => failingSlot (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (hfail i))
        h₂.action.count hslot
      let _ : ∀ i, IsSemisimpleRing ((q (e₁ (e₂ i))).side d).coeff :=
        fun i => (q (e₁ (e₂ i))).semisimple d
      have hcut := Subfields.pairTableCutWord h₂ hb₂ hspan p₀ hc1 hc2 S hpf
      refine (LinearDispatched.cut
        (fun i => Subfields.pairTableCut (q (e₁ (e₂ i))) (A (e₁ (e₂ i))) (p₀ i) (hspan i) S (hpf i))
        hcut).congr fun i => ?_
      dsimp only [Comparison.linear]
      rw [dite_eq_left (e₂ i).property, dite_eq_right i.property]
  · let e₁ := @Subtype.val α (fun i => centerClosure ((A i).rules.K (A i).first) ≠ ⊤)
    have h₁ := h.reindex e₁
    let hproper : ∀ i, centerClosure ((A (e₁ i)).rules.K (A (e₁ i)).first) ≠ ⊤ :=
      fun i => i.property
    refine (LinearDispatched.selected
      (fun i => enlargeDemand (A (e₁ i)) (hproper i))
      (fun i => enlargeDemand_linear (A (e₁ i)) (hproper i))
      (fun i => enlargeDemand_n_le_sq (A (e₁ i)) (hproper i))
      (fun i => enlargeDemand_size (A (e₁ i)) (hproper i))
      (Subfields.listedEnlarge h₁ hproper)).congr fun i => ?_
    dsimp only [Comparison.linear]
    rw [dite_eq_right i.property]

/-- Physical RAM replay of `Comparison.linearSolved` using the built-in `SmallTable.solver`. -/
theorem linearSolved [∀ i, DecidableEq (G i)] [∀ i, Finite (G i)]
    (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (f : ∀ i, ¬ Common.Successful (A i).rules (q i).gens) :
    LinearDispatched Γ q d A (fun i => (q i).linearSolved d (A i) (f i)) :=
  h.linear hb SmallTable.solver f

end Listed

end Dispatch

end GI.RAM.Auxiliary.SingleExponential.Components
