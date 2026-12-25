module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Walk

@[expose] public section

/-!
# Displayed agreement tests on arrivals

Decide in RAM whether a displayed quantity takes one value on all
arrivals of every ordered pair of vertices, and instantiate the test
with the arrival costs.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components

noncomputable section

/-- Agreement on a subtype may be tested on the numbered representatives. -/
theorem agree_iff {I' I B : Type} (e : I' ≃ I) {P : I → Prop} (f : {k // P k} → B) :
    (∀ (k₁ k₂ : I') (h₁ : P (e k₁)) (h₂ : P (e k₂)), f ⟨e k₁, h₁⟩ = f ⟨e k₂, h₂⟩) ↔
      ∀ a b : {k // P k}, f a = f b := by
  constructor
  · intro H a b
    have ha : P (e (e.symm a.val)) := (e.apply_symm_apply a.val).symm ▸ a.property
    have hb : P (e (e.symm b.val)) := (e.apply_symm_apply b.val).symm ▸ b.property
    have hab := H (e.symm a.val) (e.symm b.val) ha hb
    have ea : (⟨e (e.symm a.val), ha⟩ : {k // P k}) = a := Subtype.ext (e.apply_symm_apply _)
    have eb : (⟨e (e.symm b.val), hb⟩ : {k // P k}) = b := Subtype.ext (e.apply_symm_apply _)
    rw [ea, eb] at hab
    exact hab
  · intro H k₁ k₂ h₁ h₂
    exact H _ _

/-- A property of all pairs may be tested on the numbered representatives. -/
theorem forall_vertices {I' I : Type} (e : I' ≃ I) (Q : I → I → Prop) :
    (∀ u v, Q (e u) (e v)) ↔ ∀ x y, Q x y := by
  constructor
  · intro H x y
    have hxy := H (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hxy
    exact hxy
  · intro H u v
    exact H _ _

theorem matrix_injective {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] (b : Basis (Fin n) (ZMod p) V) :
    Function.Injective (matrix b) :=
  Codec.nat.list.list.injective.comp
    (List.map_injective_iff.mpr (Affine.values_injective (axes b)))

/-- Linear maps with the same displayed columns are equal. -/
theorem columns_inj {p n m : ℕ} [Fact p.Prime] {V W : Type}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) W)
    (S T : V →ₗ[ZMod p] W) (h : BasisRAM.columns b c S = BasisRAM.columns b c T) : S = T := by
  rw [BasisRAM.columns_eq, BasisRAM.columns_eq] at h
  have hl := List.map_inj_left.mp (matrix_injective c h)
  exact b.ext fun j => hl j (List.mem_finRange j)

section Agreement

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]

/-- A displayed value attached to every displayed arrival, in every extended context. -/
def ArrivalWord (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual) (n : α → ℕ)
    (val : ∀ i (u v : Fin (qVCount (q i))),
      (qNet (q i) (hf i) (he i)).Arrival (n i) (qVNum (q i) u) (qVNum (q i) v) → Bits) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ (u v k : ∀ b, Fin (qVCount (q (e b)))),
      Num Δ (fun b => (u b).val) → Num Δ (fun b => (v b).val) → Num Δ (fun b => (k b).val) →
      ∀ hlast : ∀ b, (qNet (q (e b)) (hf (e b)) (he (e b))).Last (n (e b))
        (qVNum (q (e b)) (u b)) (qVNum (q (e b)) (v b)) (qVNum (q (e b)) (k b)),
      Word Δ (fun b => val (e b) (u b) (v b) ⟨qVNum (q (e b)) (k b), hlast b⟩)

/-- Agreement of two displayed arrivals of one displayed ordered pair. -/
theorem agreeAt (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (val : ∀ i (u v : Fin (qVCount (q i))),
      (qNet (q i) (hf i) (he i)).Arrival (n i) (qVNum (q i) u) (qVNum (q i) v) → Bits)
    (hval : ArrivalWord Γ q hf he n val)
    (u v k₁ k₂ : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val))
    (hk₁ : Num Γ (fun i => (k₁ i).val)) (hk₂ : Num Γ (fun i => (k₂ i).val)) :
    Num Γ (fun i => bit (∀
      (h₁ : (qNet (q i) (hf i) (he i)).Last (n i)
        (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) (k₁ i)))
      (h₂ : (qNet (q i) (hf i) (he i)).Last (n i)
        (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) (k₂ i))),
      val i (u i) (v i) ⟨qVNum (q i) (k₁ i), h₁⟩ = val i (u i) (v i) ⟨qVNum (q i) (k₂ i), h₂⟩)) := by
  have hl₁ := lastBit h hf he n hn u v k₁ hu hv hk₁
  have hl₂ := lastBit h hf he n hn u v k₂ hu hv hk₂
  let P₁ : α → Prop := fun i => (qNet (q i) (hf i) (he i)).Last (n i)
    (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) (k₁ i))
  let P₂ : α → Prop := fun i => (qNet (q i) (hf i) (he i)).Last (n i)
    (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) (k₂ i))
  apply cases_word (P := P₁) hl₁
  · apply cases_word (P := fun y : {i // P₁ i} => P₂ y.val) (hl₂.reindex Subtype.val)
    · have w₁ := hval
        (Δ := (Γ.reindex (@Subtype.val α P₁)).reindex
          (@Subtype.val {i // P₁ i} fun y => P₂ y.val))
        (fun z => z.val.val) ⟨id, fun _ _ => rfl⟩
        (fun z => u z.val.val) (fun z => v z.val.val) (fun z => k₁ z.val.val)
        ((hu.reindex _).reindex _) ((hv.reindex _).reindex _) ((hk₁.reindex _).reindex _)
        (fun z => z.val.property)
      have w₂ := hval
        (Δ := (Γ.reindex (@Subtype.val α P₁)).reindex
          (@Subtype.val {i // P₁ i} fun y => P₂ y.val))
        (fun z => z.val.val) ⟨id, fun _ _ => rfl⟩
        (fun z => u z.val.val) (fun z => v z.val.val) (fun z => k₂ z.val.val)
        ((hu.reindex _).reindex _) ((hv.reindex _).reindex _) ((hk₂.reindex _).reindex _)
        (fun z => z.property)
      refine (Affine.Principal.equal_num w₁ w₂).congr fun z => ?_
      exact congrArg bit (propext ⟨fun e _ _ => e, fun f => f z.val.property z.property⟩)
    · refine (Num.const _ 1).congr fun z => ?_
      exact (bit_true (fun _ h₂ => absurd h₂ z.property)).symm
  · refine (Num.const _ 1).congr fun z => ?_
    exact (bit_true (fun h₁ => absurd h₁ z.property)).symm

/-- Agreement of all arrivals of all ordered pairs. -/
theorem arrivalsAgreeBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (val : ∀ i (u v : Fin (qVCount (q i))),
      (qNet (q i) (hf i) (he i)).Arrival (n i) (qVNum (q i) u) (qVNum (q i) v) → Bits)
    (hval : ArrivalWord Γ q hf he n val) :
    Num Γ (fun i => bit (∀ (u v : Fin (qVCount (q i)))
      (a b : (qNet (q i) (hf i) (he i)).Arrival (n i) (qVNum (q i) u) (qVNum (q i) v)),
      val i u v a = val i u v b)) := by
  let Γ₁ := Γ.bindFin fun i => qVCount (q i)
  let Γ₂ := Γ₁.bindFin fun z => qVCount (q z.1)
  let Γ₃ := Γ₂.bindFin fun z => qVCount (q z.1.1)
  let Γ₄ := Γ₃.bindFin fun z => qVCount (q z.1.1.1)
  have inc : Inclusion Γ Γ₄ (fun z => z.1.1.1.1) :=
    ⟨fun k => some (some (some (some k))), fun _ _ => rfl⟩
  have hV : Num Γ (fun i => qVCount (q i)) := vertexCountNum h
  have hV₁ : Num Γ₁ (fun z => qVCount (q z.1)) := hV.liftFin _
  have hV₂ : Num Γ₂ (fun z => qVCount (q z.1.1)) := hV₁.liftFin _
  have hV₃ : Num Γ₃ (fun z => qVCount (q z.1.1.1)) := hV₂.liftFin _
  have hu : Num Γ₄ (fun z => z.1.1.1.2.val) :=
    (((Num.finIndex Γ fun i => qVCount (q i)).liftFin _).liftFin _).liftFin _
  have hv : Num Γ₄ (fun z => z.1.1.2.val) :=
    ((Num.finIndex Γ₁ fun z => qVCount (q z.1)).liftFin _).liftFin _
  have hk₁ : Num Γ₄ (fun z => z.1.2.val) :=
    (Num.finIndex Γ₂ fun z => qVCount (q z.1.1)).liftFin _
  have hk₂ : Num Γ₄ (fun z => z.2.val) := Num.finIndex Γ₃ fun z => qVCount (q z.1.1.1)
  have h4 := agreeAt (Γ := Γ₄) (q := fun z => q z.1.1.1.1) (h.weaken inc)
    (fun z => hf z.1.1.1.1) (fun z => he z.1.1.1.1) (fun z => n z.1.1.1.1) (hn.weaken inc)
    (fun z => val z.1.1.1.1)
    (fun e' inc' => hval (fun b => (e' b).1.1.1.1)
      ⟨inc'.port ∘ inc.port, fun k b => (inc'.value (inc.port k) b).trans (inc.value k _)⟩)
    (fun z => z.1.1.1.2) (fun z => z.1.1.2) (fun z => z.1.2) (fun z => z.2) hu hv hk₁ hk₂
  have h3 := allFin (Γ := Γ₃) (k := fun z => qVCount (q z.1.1.1))
    (P := fun z k₂ => ∀
      (h₁ : (qNet (q z.1.1.1) (hf z.1.1.1) (he z.1.1.1)).Last (n z.1.1.1)
        (qVNum (q z.1.1.1) z.1.1.2) (qVNum (q z.1.1.1) z.1.2) (qVNum (q z.1.1.1) z.2))
      (h₂ : (qNet (q z.1.1.1) (hf z.1.1.1) (he z.1.1.1)).Last (n z.1.1.1)
        (qVNum (q z.1.1.1) z.1.1.2) (qVNum (q z.1.1.1) z.1.2) (qVNum (q z.1.1.1) k₂)),
      val z.1.1.1 z.1.1.2 z.1.2 ⟨qVNum (q z.1.1.1) z.2, h₁⟩ =
        val z.1.1.1 z.1.1.2 z.1.2 ⟨qVNum (q z.1.1.1) k₂, h₂⟩) hV₃ h4
  have h2 := allFin (Γ := Γ₂) (k := fun z => qVCount (q z.1.1))
    (P := fun z k₁ => ∀ (k₂ : Fin (qVCount (q z.1.1)))
      (h₁ : (qNet (q z.1.1) (hf z.1.1) (he z.1.1)).Last (n z.1.1)
        (qVNum (q z.1.1) z.1.2) (qVNum (q z.1.1) z.2) (qVNum (q z.1.1) k₁))
      (h₂ : (qNet (q z.1.1) (hf z.1.1) (he z.1.1)).Last (n z.1.1)
        (qVNum (q z.1.1) z.1.2) (qVNum (q z.1.1) z.2) (qVNum (q z.1.1) k₂)),
      val z.1.1 z.1.2 z.2 ⟨qVNum (q z.1.1) k₁, h₁⟩ =
        val z.1.1 z.1.2 z.2 ⟨qVNum (q z.1.1) k₂, h₂⟩) hV₂ h3
  have h1 := allFin (Γ := Γ₁) (k := fun z => qVCount (q z.1))
    (P := fun z v => ∀ (k₁ k₂ : Fin (qVCount (q z.1)))
      (h₁ : (qNet (q z.1) (hf z.1) (he z.1)).Last (n z.1)
        (qVNum (q z.1) z.2) (qVNum (q z.1) v) (qVNum (q z.1) k₁))
      (h₂ : (qNet (q z.1) (hf z.1) (he z.1)).Last (n z.1)
        (qVNum (q z.1) z.2) (qVNum (q z.1) v) (qVNum (q z.1) k₂)),
      val z.1 z.2 v ⟨qVNum (q z.1) k₁, h₁⟩ = val z.1 z.2 v ⟨qVNum (q z.1) k₂, h₂⟩) hV₁ h2
  have h0 := allFin (Γ := Γ) (k := fun i => qVCount (q i))
    (P := fun i u => ∀ (v k₁ k₂ : Fin (qVCount (q i)))
      (h₁ : (qNet (q i) (hf i) (he i)).Last (n i)
        (qVNum (q i) u) (qVNum (q i) v) (qVNum (q i) k₁))
      (h₂ : (qNet (q i) (hf i) (he i)).Last (n i)
        (qVNum (q i) u) (qVNum (q i) v) (qVNum (q i) k₂)),
      val i u v ⟨qVNum (q i) k₁, h₁⟩ = val i u v ⟨qVNum (q i) k₂, h₂⟩) hV h1
  refine h0.congr fun i => congrArg bit (propext ?_)
  exact forall_congr' fun u => forall_congr' fun v => agree_iff (qVNum (q i)) (val i u v)

/-- Encoded cost of an arrival. -/
def costVal (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual) (n : α → ℕ) (t : Bool)
    (g : ∀ i, G i) (i : α) (u v : Fin (qVCount (q i)))
    (a : (qNet (q i) (hf i) (he i)).Arrival (n i) (qVNum (q i) u) (qVNum (q i) v)) : Bits :=
  vector (qVBasis (q i) (qVNum (q i) v)).2
    (((qGuide (q i) (hf i) (he i)).arc a).cost t (g i)).val

theorem costVal_word (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    ArrivalWord Γ q hf he n (costVal hf he n t g) := by
  intro β Δ e inc u v k hu hv hk hlast
  exact arrivalArcCost (Γ := Δ) (q := fun b => q (e b)) (h.weaken inc)
    (fun b => hf (e b)) (fun b => he (e b))
    (fun b => n (e b)) (hn.weaken inc) u v k hu hv hk hlast t (fun b => g (e b))
    (Word.weaken hg inc)

theorem costVal_iff (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual) (n : α → ℕ) (t : Bool)
    (g : ∀ i, G i) (i : α) :
    (∀ (u v : Fin (qVCount (q i)))
      (a b : (qNet (q i) (hf i) (he i)).Arrival (n i) (qVNum (q i) u) (qVNum (q i) v)),
      costVal hf he n t g i u v a = costVal hf he n t g i u v b) ↔
      (qGuide (q i) (hf i) (he i)).Equal (n i) t (g i) := by
  refine Iff.trans ?_ (forall_vertices (qVNum (q i))
    (fun x y => ∀ a b : (qNet (q i) (hf i) (he i)).Arrival (n i) x y,
      ((qGuide (q i) (hf i) (he i)).arc a).cost t (g i) =
        ((qGuide (q i) (hf i) (he i)).arc b).cost t (g i)))
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun a =>
    forall_congr' fun b => ?_
  constructor
  · intro hab
    exact Units.ext (vector_injective (qVBasis (q i) (qVNum (q i) v)).2 hab)
  · intro hab
    exact congrArg (fun c : (Corner (qVNum (q i) v).2)ˣ =>
      vector (qVBasis (q i) (qVNum (q i) v)).2 c.val) hab

/-- Observable bit for equality of all arrival costs `Guide.Equal`. -/
theorem equalBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Num Γ (fun i => bit ((qGuide (q i) (hf i) (he i)).Equal (n i) t (g i))) :=
  (arrivalsAgreeBit h hf he n hn (costVal hf he n t g) (costVal_word h hf he n hn t g hg)).congr
    fun i => congrArg bit (propext (costVal_iff hf he n t g i))

/-- Encoded algebra map of an arrival. -/
def mapVal (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual) (n : α → ℕ)
    (i : α) (u v : Fin (qVCount (q i)))
    (a : (qNet (q i) (hf i) (he i)).Arrival (n i) (qVNum (q i) u) (qVNum (q i) v)) : Bits :=
  BasisRAM.columns (qVBasis (q i) (qVNum (q i) u)).2 (qVBasis (q i) (qVNum (q i) v)).2
    ((qGuide (q i) (hf i) (he i)).arc a).map.toLinearMap

theorem mapVal_word (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n) : ArrivalWord Γ q hf he n (mapVal hf he n) := by
  intro β Δ e inc u v k hu hv hk hlast
  exact (arrivalArcMap (Γ := Δ) (q := fun b => q (e b)) (h.weaken inc)
    (fun b => hf (e b)) (fun b => he (e b))
    (fun b => n (e b)) (hn.weaken inc) u v k hu hv hk hlast).images

theorem mapVal_iff (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual) (n : α → ℕ) (i : α) :
    (∀ (u v : Fin (qVCount (q i)))
      (a b : (qNet (q i) (hf i) (he i)).Arrival (n i) (qVNum (q i) u) (qVNum (q i) v)),
      mapVal hf he n i u v a = mapVal hf he n i u v b) ↔
      ∀ x y, (qGuide (q i) (hf i) (he i)).Uniform (n i) x y := by
  refine Iff.trans ?_ (forall_vertices (qVNum (q i))
    (fun x y => (qGuide (q i) (hf i) (he i)).Uniform (n i) x y))
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun a =>
    forall_congr' fun b => ?_
  constructor
  · intro hab
    have hlin := columns_inj (qVBasis (q i) (qVNum (q i) u)).2 (qVBasis (q i) (qVNum (q i) v)).2
      ((qGuide (q i) (hf i) (he i)).arc a).map.toLinearMap
      ((qGuide (q i) (hf i) (he i)).arc b).map.toLinearMap hab
    exact AlgEquiv.ext fun x => LinearMap.congr_fun hlin x
  · intro hab
    exact congrArg (fun m : Corner (qVNum (q i) u).2 ≃ₐ[ZMod (p i)] Corner (qVNum (q i) v).2 =>
      BasisRAM.columns (qVBasis (q i) (qVNum (q i) u)).2 (qVBasis (q i) (qVNum (q i) v)).2
        m.toLinearMap) hab

/-- Observable bit: all arrivals of every ordered pair induce the same algebra map. -/
theorem allUniformBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n) :
    Num Γ (fun i => bit (∀ x y, (qGuide (q i) (hf i) (he i)).Uniform (n i) x y)) :=
  (arrivalsAgreeBit h hf he n hn (mapVal hf he n) (mapVal_word h hf he n hn)).congr
    fun i => congrArg bit (propext (mapVal_iff hf he n i))

end Agreement

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
