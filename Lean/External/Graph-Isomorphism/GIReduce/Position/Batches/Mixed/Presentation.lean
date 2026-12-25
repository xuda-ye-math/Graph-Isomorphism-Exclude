module

public import GIReduce.Position.Batches.PrimeLifts
public import GIReduce.Position.Batches.Mixed.Cell
public import GIReduce.Position.Batches.Mixed.Enumeration
public import GIReduce.Position.Batches.Generated

@[expose] public section

/-!
# Input data for computing a mixed entry

The two generator lists describe the ambient and actual groups. A
faithful domain carries the anchor of each position. All cyclic rows,
batch elements, corrected lifts and projections back into the actual
group are obtained from these data and the three supplied bases.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Tables WreathAction GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

variable {G X L P : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ}

structure Presentation (A : Layout G X ι) (η : L →* A.ambient) (P : Type) (t : ℕ) where
  domain : Domain A.action P
  positions : List X
  complete : ∀ i, i ∈ positions
  distinct : positions.Nodup
  ambient : List A.ambient
  ambient_top : listGroup ambient = ⊤
  actual : List L
  actual_top : listGroup actual = ⊤
  injective : Function.Injective η
  sizes : ∀ i, Nat.card (A.locals (A.color i)) ≤ 2^t

namespace Presentation

variable (R : Presentation A η P t) (B : Finset X)

def listed : List B :=
  (R.positions.filter (fun i => decide (i ∈ B))).pmap (P := fun i => i ∈ B)
    (fun i hi => ⟨i,hi⟩) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem listed_complete (i : B) : i ∈ R.listed B :=
  List.mem_pmap.mpr ⟨i.val,List.mem_filter.mpr ⟨R.complete _,decide_eq_true i.property⟩,rfl⟩

theorem listed_length : (R.listed B).length = Nat.card B := by
  have he : (R.positions.filter (fun i => decide (i ∈ B))).toFinset = B := by
    ext i
    simp [R.complete]
  rw [listed,List.length_pmap,← List.toFinset_card_of_nodup (R.distinct.filter _),he,
    Nat.card_eq_fintype_card,Fintype.card_coe]

variable [Fintype P] [DecidableEq P]

def recover := Coupling.recover η R.domain.action R.domain.points R.actual

theorem recover_left : Function.LeftInverse R.recover η :=
  Coupling.recover_left _ _ _ _ R.injective R.domain.injective R.domain.complete R.actual_top

variable [DecidableEq G] [DecidableEq F] {c k m n : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (D : Context F A.ambient V C) (e : Basis (Fin k) (ZMod c) F)
  (a : Basis (Fin m) F C) (b : Basis (Fin n) F V) (x : V)

def elements := A.elements B R.domain R.positions R.ambient R.complete R.ambient_top t

theorem elements_complete [Finite G] (g : A.batch B) : g ∈ R.elements B :=
  A.elements_complete B R.domain R.positions R.ambient R.complete R.ambient_top t R.sizes g

theorem elements_length [Finite G] : (R.elements B).length ≤ Layout.cap B.card t :=
  A.elements_length B R.domain R.positions R.ambient R.complete R.ambient_top t R.sizes

def cyclic := D.spanRows b (A.independent R.domain R.positions R.ambient B) x

omit [DecidableEq G] in
theorem cyclic_spec :
    (R.cyclic B D b x).length ≤ n ∧ LinearIndependent F (R.cyclic B D b x).get ∧
      rowSpan F (R.cyclic B D b x) = D.orbitSpan (A.complement B) x :=
  D.spanRows_correct b _ x (A.independent_group R.domain R.positions R.ambient
    R.complete R.ambient_top B)

def corrections (B : Finset X) :
    D.Corrections (A.batch B) (D.orbitSpan (A.complement B) x) :=
  let := A.ambientEq
  D.primeLifts e a b (R.cyclic B D b x) (R.cyclic_spec B D b x).2.2 _

end Presentation
end GI.Position.Batches.Mixed
