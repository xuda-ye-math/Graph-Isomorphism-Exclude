module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Cases
public import GIReduce.Auxiliary.SingleExponential.Operators.Paths.PairTest

@[expose] public section

/-!
# Choosing a pair of endpoints with different arrival maps

Scan the numbered pairs in product order. Orient the first mismatch so that
the second endpoint has the larger orbit. Coherence at the preceding stage
preserves the mismatch when the pair is reversed.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

structure Task where
  p : ℕ
  [prime : Fact p.Prime]
  G : Type
  X : Type
  W : Type
  [group : Group G]
  [decG : DecidableEq G]
  [finiteX : Fintype X]
  [decX : DecidableEq X]
  [ring : Ring W]
  [algebra : Algebra (ZMod p) W]
  [finiteW : Finite W]
  q : Comparison p G X W
  hf : q.full
  he : q.individual
  bad : q.goal ≠ Set.univ
  mismatch : ¬ StageUniform q hf he bad
  m : ℕ
  cap : q.Capacity (m - 1)
  room : q.ambient.1 ≤ m ^ 4

attribute [instance] Task.prime Task.group Task.decG Task.finiteX Task.decX Task.ring
  Task.algebra Task.finiteW

namespace Task

variable (a : Task)

instance finiteG : Finite a.G := Finite.of_injective a.q.π a.q.inj

abbrev s := Fintype.card a.X
abbrev V := qVCount a.q
abbrev idx := qVNum a.q
abbrev w := a.q.witnesses a.he
abbrev N := qNet a.q a.hf a.he
abbrev D := qGuide a.q a.hf a.he
abbrev n := (qStage a.q a.hf a.he a.bad).val
abbrev test := NonuniformSlot a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.n
abbrev slot := firstNonuniformSlot a.q.aBasis.2 a.q.bBasis.2 a.hf a.w
  (n := a.n) a.mismatch
abbrev start := orientedPair a.q.aBasis.2 a.q.bBasis.2 a.hf a.w
  (n := a.n) a.mismatch a.q.gens
abbrev v := pairV0 a.q.aBasis.2 a.q.bBasis.2 a.start.1
abbrev u := pairW0 a.q.aBasis.2 a.q.bBasis.2 a.start.2
abbrev deck := pairDeck a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top
abbrev row := pairAt a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top
abbrev coherent : a.N.Coherent a.n := qStage_coherent a.q a.hf a.he a.bad

theorem unequal : ¬ a.D.Uniform a.n a.v a.u :=
  orientedPair_nonuniform a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.mismatch a.coherent a.q.gens

theorem smaller : Nat.card (a.N.vertexOrbit a.v) ≤ Nat.card (a.N.vertexOrbit a.u) :=
  orientedPair_orbit_le a.q.aBasis.2 a.q.bBasis.2 a.hf a.w (n := a.n) a.mismatch a.q.top

end Task

abbrev Given {α : Type} (Γ : Context α) (a : α → Task) := Known Γ (fun i => (a i).q)

section

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

set_option maxHeartbeats 390000 in
theorem uniformBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n) (u v : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit ((qGuide (q i) (hf i) (he i)).Uniform (n i)
      (qVNum (q i) (u i)) (qVNum (q i) (v i)))) := by
  let m := fun i => qVCount (q i)
  let Δ := (Γ.bindFin m).bindFin fun z => m z.1
  have inc : Inclusion Γ Δ (fun z => z.1.1) := ⟨fun k => some (some k), fun _ _ => rfl⟩
  let val := mapVal hf he n
  let P := fun i k₁ k₂ => ∀
    (h₁ : (qNet (q i) (hf i) (he i)).Last (n i)
      (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) k₁))
    (h₂ : (qNet (q i) (hf i) (he i)).Last (n i)
      (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) k₂)),
    val i (u i) (v i) ⟨qVNum (q i) k₁, h₁⟩ = val i (u i) (v i) ⟨qVNum (q i) k₂, h₂⟩
  have h₂ : Num Δ (fun z => bit (P z.1.1 z.1.2 z.2)) :=
    agreeAt (Γ := Δ) (q := fun z => q z.1.1) (h.weaken inc)
      (fun z => hf z.1.1) (fun z => he z.1.1) (fun z => n z.1.1) (hn.weaken inc)
      (fun z => val z.1.1)
      (mapVal_word (Γ := Δ) (q := fun z => q z.1.1) (h.weaken inc)
         (fun z => hf z.1.1) (fun z => he z.1.1) (fun z => n z.1.1) (hn.weaken inc))
      (fun z => u z.1.1) (fun z => v z.1.1) (fun z => z.1.2) (fun z => z.2)
      (hu.weaken inc) (hv.weaken inc) ((Num.finIndex Γ m).liftFin _) (Num.finIndex _ _)
  have hm := vertexCountNum h
  have h₁ := allFin (P := fun z k => P z.1 z.2 k) (hm.liftFin m) h₂
  refine (allFin (P := fun i k => ∀ j, P i k j) hm h₁).congr fun i => congrArg bit (propext ?_)
  refine (agree_iff (qVNum (q i)) (val i (u i) (v i))).trans ?_
  refine forall_congr' fun a => forall_congr' fun b => ?_
  constructor
  · intro hab
    exact AlgEquiv.ext fun x => LinearMap.congr_fun
      (columns_inj (qVBasis (q i) (qVNum (q i) (u i))).2 (qVBasis (q i) (qVNum (q i) (v i))).2
        ((qGuide (q i) (hf i) (he i)).arc a).map.toLinearMap
        ((qGuide (q i) (hf i) (he i)).arc b).map.toLinearMap hab) x
  · intro hab
    exact congrArg (fun f : Corner (qVNum (q i) (u i)).2 ≃ₐ[ZMod (p i)]
        Corner (qVNum (q i) (v i)).2 => BasisRAM.columns
          (qVBasis (q i) (qVNum (q i) (u i))).2 (qVBasis (q i) (qVNum (q i) (v i))).2
          f.toLinearMap) hab

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem slotBit (h : Given Γ a) (r : ∀ i, Fin ((a i).V * (a i).V))
    (hr : Num Γ (fun i => (r i).val)) :
    Num Γ (fun i => bit ((a i).test (r i))) := by
  obtain ⟨hd, hm⟩ := View.split r (vertexCountNum h) hr
  have hn := stageNum h (fun i => (a i).hf) (fun i => (a i).he) (fun i => (a i).bad)
  apply (bit_not (uniformBit h (fun i => (a i).hf) (fun i => (a i).he)
    (fun i => (a i).n) hn (fun i => (r i).divNat) (fun i => (r i).modNat) hd hm)).congr
  intro i
  rw [qVNum_eq]
  rfl

theorem slotNum (h : Given Γ a) : Num Γ (fun i => (a i).slot.val) := by
  let m := fun i => (a i).V * (a i).V
  have hV := vertexCountNum h
  have ext : Given (Γ.bindFin m) (fun z => a z.1) :=
    h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  refine firstFin (Γ := Γ) (n := m) (p := fun i => (a i).test)
    (hV.mul hV) (slotBit ext Sigma.snd (Num.finIndex Γ m)) (fun i => (a i).slot) ?_ ?_
  · intro i
    let b := a i
    exact firstNonuniformSlot_spec b.q.aBasis.2 b.q.bBasis.2 b.hf b.w (n := b.n) b.mismatch
  intro i
  let b := a i
  exact firstNonuniformSlot_min b.q.aBasis.2 b.q.bBasis.2 b.hf b.w (n := b.n) b.mismatch

theorem startNum (h : Given Γ a) :
    Num Γ (fun i => (a i).start.1.val) ∧ Num Γ (fun i => (a i).start.2.val) := by
  let r := fun i => (a i).slot
  obtain ⟨hd, hm⟩ := View.split r (vertexCountNum h) (slotNum h)
  have u := vertexOrbitSizeNum h (fun i => (r i).divNat) hd
  have v := vertexOrbitSizeNum h (fun i => (r i).modNat) hm
  refine ⟨(u.iteLe v hd hm).congr fun i => ?_, (u.iteLe v hm hd).congr fun i => ?_⟩
  all_goals
    dsimp only [Task.start, orientedPair, r, Task.slot]
    split <;> rfl

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
