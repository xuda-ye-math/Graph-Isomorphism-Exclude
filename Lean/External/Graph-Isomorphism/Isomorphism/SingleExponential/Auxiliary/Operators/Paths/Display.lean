module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Search

@[expose] public section

/-!
# Displayed vertices of the path network

Render the numbered vertices, their action, orbit sizes and adjacency.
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

section NetworkDisplay

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)]

/-- Opaque shorthand for the path network of a full, individual comparison `q`. -/
def qNet {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) :
    Network (ZMod p) G (Vertex q.P q.R) (fun v => Corner v.2) :=
  network hf (q.witnesses he)

/-- Opaque shorthand for the computable BFS guide on `qNet`. -/
def qGuide {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) :
    (qNet q hf he).Guide :=
  bfsGuide q.aBasis.2 q.bBasis.2 hf (q.witnesses he)

/-- Total vertex count of `qNet`. -/
abbrev qVCount {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) : ℕ :=
  vertexCount q.aBasis.2 q.bBasis.2

theorem qVCount_eq {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) :
    qVCount q = q.rightLabels.length + q.leftLabels.length := rfl

/-- Opaque shorthand for the canonical vertex numbering `Fin (qVCount q) ≃ Vertex q.P q.R`. -/
def qVNum {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) : Fin (qVCount q) ≃ Vertex q.P q.R :=
  vertexNum q.aBasis.2 q.bBasis.2

/-- Corner basis at any vertex `v : Vertex q.P q.R`. -/
abbrev qVBasis {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (v : Vertex q.P q.R) : IndexedBasis (ZMod p) (Corner v.2) :=
  q.localBasis v.1 v.2

theorem qVNum_eq {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) : qVNum q = vertexNum q.aBasis.2 q.bBasis.2 := rfl

theorem qVNum_lt {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {i : Fin (qVCount q)} (hi : i.val < q.rightLabels.length) :
    qVNum q i = ⟨Hand.right, q.rightLabels.get ⟨i.val, hi⟩⟩ :=
  vertexNum_lt q.aBasis.2 q.bBasis.2 hi

theorem qVNum_ge {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {i : Fin (qVCount q)} (hi : q.rightLabels.length ≤ i.val) :
    qVNum q i = ⟨Hand.left, q.leftLabels.get ⟨i.val - q.rightLabels.length, by
      have hlt : i.val < q.rightLabels.length + q.leftLabels.length := by
        rw [← qVCount_eq]; exact i.isLt
      omega⟩⟩ :=
  vertexNum_ge q.aBasis.2 q.bBasis.2 hi

theorem qVNum_act {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (i : Fin (qVCount q)) (g : G) :
    qVNum q ((numberedVertexAction q.aBasis.2 q.bBasis.2).act i g) =
      (vertexAction q.P q.R).act (qVNum q i) g :=
  vertexNum_act q.aBasis.2 q.bBasis.2 i g

theorem qVNum_get {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (i : Fin (qVCount q)) :
    (vertexList q.aBasis.2 q.bBasis.2).get
      (i.cast (vertexList_length q.aBasis.2 q.bBasis.2).symm) = qVNum q i := rfl

theorem qVNum_get' {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (k : Fin (vertexList q.aBasis.2 q.bBasis.2).length) :
    (vertexList q.aBasis.2 q.bBasis.2).get k =
      qVNum q (k.cast (vertexList_length q.aBasis.2 q.bBasis.2)) := by
  have h := qVNum_get q (k.cast (vertexList_length q.aBasis.2 q.bBasis.2))
  have hk : (k.cast (vertexList_length q.aBasis.2 q.bBasis.2)).cast
      (vertexList_length q.aBasis.2 q.bBasis.2).symm = k :=
    Fin.ext (by simp only [Fin.val_cast])
  exact (congrArg (vertexList q.aBasis.2 q.bBasis.2).get hk.symm).trans h

attribute [irreducible] qVNum

/-- Extract the center component of a vertex whose hand is known to equal `d`. -/
def vertexAs {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {d : Hand} (v : Vertex P R) (h : v.1 = d) : (vertex P R d).Center :=
  h ▸ v.2

theorem vertexAs_eq {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {d : Hand} (v : Vertex P R) (h : v.1 = d) :
    v = ⟨d, vertexAs v h⟩ := by
  rcases v with ⟨d', c⟩
  cases h
  rfl

/-- Observable total vertex count `qVCount`. -/
theorem vertexCountNum (h : Known Γ q) : Num Γ (fun i => qVCount (q i)) :=
  h.toView.rightCount.add h.toView.leftCount

/-- Observable bit testing whether a numbered vertex lies on the right side. -/
theorem vertexIsRightBit (h : Known Γ q)
    (v : ∀ i, Fin (qVCount (q i))) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit ((qVNum (q i) (v i)).1 = Hand.right)) := by
  refine (hv.iteLt h.toView.rightCount (Num.const _ 1) (Num.const _ 0)).congr fun i => ?_
  by_cases hlt : (v i).val < (q i).rightLabels.length
  · rw [ite_eq_left hlt, qVNum_lt (q i) hlt]
    exact (bit_true rfl).symm
  · rw [ite_eq_right hlt, qVNum_ge (q i) (Nat.le_of_not_lt hlt)]
    exact (bit_false (show Hand.left ≠ Hand.right by decide)).symm

/-- Display the ambient vector of a numbered vertex's central idempotent. -/
theorem vertexCenterWord (h : Known Γ q)
    (v : ∀ i, Fin (qVCount (q i))) (hv : Num Γ (fun i => (v i).val)) :
    Word Γ (fun i => vector (q i).ambient.2 (qVNum (q i) (v i)).2.val.val) := by
  have hlt : Num Γ (fun i => bit ((v i).val < (q i).rightLabels.length)) :=
    (hv.iteLt h.toView.rightCount (Num.const _ 1) (Num.const _ 0)).congr fun i => by
      by_cases h' : (v i).val < (q i).rightLabels.length <;> simp [bit, h']
  apply cases_word hlt
  · let e := @Subtype.val α (fun i => (v i).val < (q i).rightLabels.length)
    have h' := h.toView.reindex e
    let idx : ∀ i : Subtype (fun i => (v i).val < (q i).rightLabels.length),
        Fin (q (e i)).rightLabels.length := fun i => ⟨(v (e i)).val, i.property⟩
    have hidx : Num (Γ.reindex e) (fun i => (idx i).val) := hv.reindex e
    have u := h'.first.source.image (l := fun i => (q (e i)).rightLabels)
      (fun _ => Subtype.val) h'.rightLabels idx hidx
    refine (h'.first.apply _ u).congr fun i => ?_
    apply congrArg (vector (q (e i)).ambient.2)
    rw [qVNum_lt (q i.val) i.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬ (v i).val < (q i).rightLabels.length)
    have h' := h.toView.reindex e
    let idx : ∀ i : Subtype (fun i => ¬ (v i).val < (q i).rightLabels.length),
        Fin (q (e i)).leftLabels.length :=
      fun i => ⟨(v (e i)).val - (q (e i)).rightLabels.length, by
        have h1 : (v (e i)).val < (q (e i)).rightLabels.length + (q (e i)).leftLabels.length := by
          rw [← qVCount_eq]; exact (v (e i)).isLt
        have h2 : (q (e i)).rightLabels.length ≤ (v (e i)).val := Nat.le_of_not_lt i.property
        omega⟩
    have hidx : Num (Γ.reindex e) (fun i => (idx i).val) :=
      (hv.reindex e).sub h'.rightCount
    have u := h'.second.source.image (l := fun i => (q (e i)).leftLabels)
      (fun _ => Subtype.val) h'.leftLabels idx hidx
    refine (h'.second.apply _ u).congr fun i => ?_
    apply congrArg (vector (q (e i)).ambient.2)
    rw [qVNum_ge (q i.val) (Nat.le_of_not_lt i.property)]
    rfl

omit [∀ i, Finite (W i)] in
private theorem vertexLiftWord_fixed (h : Known Γ q) (d : Hand)
    (z : ∀ i, ((q i).side d).Center)
    (v : ∀ i, Vertex (q i).P (q i).R) (hv : ∀ i, v i = ⟨d, z i⟩)
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (q i).ambient.2 (((q i).side (v i).1).lift (g i)).val) := by
  have heq : v = fun i => ⟨d, z i⟩ := funext hv
  subst heq
  exact h.atLabel d g hg

omit [∀ i, Finite (W i)] in
/-- Display the ambient vector of `((q i).side (v i).1).lift (g i)` for a mixed-hand vertex `v`. -/
theorem vertexLiftWord (h : Known Γ q)
    (v : ∀ i, Vertex (q i).P (q i).R)
    (hd : Num Γ (fun i => bit ((v i).1 = Hand.right)))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (q i).ambient.2 (((q i).side (v i).1).lift (g i)).val) := by
  apply cases_word hd
  · let e := @Subtype.val α (fun i => (v i).1 = Hand.right)
    exact vertexLiftWord_fixed (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
      .right (fun i => vertexAs (v (e i)) i.property)
      (fun i => v (e i)) (fun i => vertexAs_eq (v (e i)) i.property)
      (fun i => g (e i)) (hg.reindex e)
  · let e := @Subtype.val α (fun i => (v i).1 ≠ Hand.right)
    have hL : ∀ i : Subtype (fun i => (v i).1 ≠ Hand.right), (v (e i)).1 = .left := fun i => by
      cases hh : (v (e i)).1
      · exact (i.property hh).elim
      · rfl
    exact vertexLiftWord_fixed (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
      .left (fun i => vertexAs (v (e i)) (hL i))
      (fun i => v (e i)) (fun i => vertexAs_eq (v (e i)) (hL i))
      (fun i => g (e i)) (hg.reindex e)

private theorem vertexCornerRing_fixed (h : Known Γ q) (d : Hand)
    (z : ∀ i, ((q i).side d).Center)
    (v : ∀ i, Vertex (q i).P (q i).R) (hv : ∀ i, v i = ⟨d, z i⟩)
    (hc : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val)) :
    Nonunit.Visible Γ (fun i => (qVBasis (q i) (v i)).2) := by
  have heq : v = fun i => ⟨d, z i⟩ := funext hv
  subst heq
  exact (h.toView.localCorner d z hc).algebra

/-- Visible ring structure on the corner basis `qVBasis (q i) (v i)` for any mixed-hand vertex `v`. -/
theorem vertexCornerRing (h : Known Γ q)
    (v : ∀ i, Vertex (q i).P (q i).R)
    (hd : Num Γ (fun i => bit ((v i).1 = Hand.right)))
    (hc : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val)) :
    Nonunit.Visible Γ (fun i => (qVBasis (q i) (v i)).2) := by
  have hL : ∀ {β : Type} (e : β → α),
      (∀ i, (v (e i)).1 ≠ Hand.right) → ∀ i, (v (e i)).1 = Hand.left := fun _ hne i => by
    cases hh : (v _).1
    · exact (hne i hh).elim
    · rfl
  have hsz : Num Γ (fun i => (qVBasis (q i) (v i)).1) := by
    apply cases_word hd
    · let e := @Subtype.val α (fun i => (v i).1 = Hand.right)
      exact (vertexCornerRing_fixed (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
        .right (fun i => vertexAs (v (e i)) i.property)
        (fun i => v (e i)) (fun i => vertexAs_eq (v (e i)) i.property) (hc.reindex e)).size
    · let e := @Subtype.val α (fun i => (v i).1 ≠ Hand.right)
      exact (vertexCornerRing_fixed (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
        .left (fun i => vertexAs (v (e i)) (hL e (fun i => i.property) i))
        (fun i => v (e i)) (fun i => vertexAs_eq (v (e i)) (hL e (fun i => i.property) i))
        (hc.reindex e)).size
  have hone : Word Γ (fun i => vector (qVBasis (q i) (v i)).2 (1 : Corner (v i).2)) := by
    apply cases_word hd
    · let e := @Subtype.val α (fun i => (v i).1 = Hand.right)
      exact (vertexCornerRing_fixed (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
        .right (fun i => vertexAs (v (e i)) i.property)
        (fun i => v (e i)) (fun i => vertexAs_eq (v (e i)) i.property) (hc.reindex e)).one
    · let e := @Subtype.val α (fun i => (v i).1 ≠ Hand.right)
      exact (vertexCornerRing_fixed (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
        .left (fun i => vertexAs (v (e i)) (hL e (fun i => i.property) i))
        (fun i => v (e i)) (fun i => vertexAs_eq (v (e i)) (hL e (fun i => i.property) i))
        (hc.reindex e)).one
  refine ⟨h.algebra.prime, hsz, hone, ?_⟩
  intro β Δ e inc x y hx hy
  apply cases_word (hd.weaken inc)
  · let f := @Subtype.val β (fun i => (v (e i)).1 = Hand.right)
    have hsub := vertexCornerRing_fixed
      ((h.weaken inc).weaken (Δ := Δ.reindex f) ⟨id, fun _ _ => rfl⟩)
      .right (fun i => vertexAs (v (e (f i))) i.property)
      (fun i => v (e (f i))) (fun i => vertexAs_eq (v (e (f i))) i.property)
      ((hc.weaken inc).reindex f)
    exact hsub.mul (fun i => x (f i)) (fun i => y (f i)) (hx.reindex f) (hy.reindex f)
  · let f := @Subtype.val β (fun i => (v (e i)).1 ≠ Hand.right)
    have hsub := vertexCornerRing_fixed
      ((h.weaken inc).weaken (Δ := Δ.reindex f) ⟨id, fun _ _ => rfl⟩)
      .left (fun i => vertexAs (v (e (f i))) (hL (e ∘ f) (fun i => i.property) i))
      (fun i => v (e (f i))) (fun i => vertexAs_eq (v (e (f i))) (hL (e ∘ f) (fun i => i.property) i))
      ((hc.weaken inc).reindex f)
    exact hsub.mul (fun i => x (f i)) (fun i => y (f i)) (hx.reindex f) (hy.reindex f)

private theorem vertexAction_iff {p : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} (u v : Vertex P R) (g : G) :
    (u.1 = v.1 ∧ u.2.val.val * ((vertex P R u.1).lift g).val =
        ((vertex P R u.1).lift g).val * v.2.val.val) ↔
      v = (vertexAction P R).act u g := by
  rcases u with ⟨du, cu⟩
  rcases v with ⟨dv, cv⟩
  constructor
  · rintro ⟨hside, hmul⟩
    dsimp only at hside hmul
    subst hside
    have hsend : (vertex P R du).send cu g = cv :=
      ((vertex P R du).sends ((vertex P R du).base g)).mpr hmul
    exact Sigma.ext rfl (heq_of_eq hsend.symm)
  · intro heq
    cases congrArg Sigma.fst heq
    have hcv : cv = (vertex P R du).send cu g := eq_of_heq (Sigma.mk.inj heq).2
    subst hcv
    exact ⟨rfl, (vertex P R du).slide ((vertex P R du).base g) cu⟩

/-- Displayed numbered vertex action `numberedVertexAction`. -/
theorem numberedVertexActionRAM (h : Known Γ q) :
    CoverRAM.Action Γ (fun i => (q i).u)
      (fun i => numberedVertexAction (q i).aBasis.2 (q i).bBasis.2) := by
  refine ⟨vertexCountNum h, ?_⟩
  intro β Δ e inc g hg
  have h' := h.weaken inc
  let V := fun i => qVCount (q (e i))
  have hV : Num Δ V := vertexCountNum h'
  have hinv : Scan.Table Δ (fun i => (q (e i)).u (g i)⁻¹) :=
    Word.congr (hg.inv h'.degree) fun i => by simp only [map_inv]
  apply Scan.table hV
  let Δ₁ := Δ.bindFin V
  have h₁ := h'.weaken (Δ := Δ₁) ⟨some, fun _ _ => rfl⟩
  have hV₁ : Num Δ₁ (fun z => V z.1) := hV.liftFin V
  have hj : Num Δ₁ (fun z => z.2.val) := Num.finIndex Δ V
  have hg₁ : Scan.Table Δ₁ (fun z => (q (e z.1)).u (g z.1)⁻¹) := hinv.liftFin V
  apply Components.locate hV₁
  let Δ₂ := Δ₁.bindFin (fun z => V z.1)
  have h₂ := h₁.weaken (Δ := Δ₂) ⟨some, fun _ _ => rfl⟩
  have hj₂ : Num Δ₂ (fun z => z.1.2.val) := hj.liftFin (fun z => V z.1)
  have hk₂ : Num Δ₂ (fun z => z.2.val) := Num.finIndex Δ₁ (fun z => V z.1)
  have hg₂ : Scan.Table Δ₂ (fun z => (q (e z.1.1)).u (g z.1.1)⁻¹) := hg₁.liftFin (fun z => V z.1)
  have hsideJ := vertexIsRightBit h₂ (fun z => z.1.2) hj₂
  have hsideK := vertexIsRightBit h₂ (fun z => z.2) hk₂
  have hsameSide : Num Δ₂ (fun z => bit ((qVNum (q (e z.1.1)) z.1.2).1 =
      (qVNum (q (e z.1.1)) z.2).1)) := by
    refine (First.Quartic.LabelScheme.bit_eq_num hsideJ hsideK).congr fun z => ?_
    apply congrArg bit
    apply propext
    cases (qVNum (q (e z.1.1)) z.1.2).1 <;> cases (qVNum (q (e z.1.1)) z.2).1 <;> simp [bit]
  have hcJ := vertexCenterWord h₂ (fun z => z.1.2) hj₂
  have hcK := vertexCenterWord h₂ (fun z => z.2) hk₂
  have hlift := vertexLiftWord h₂ (fun z => qVNum (q (e z.1.1)) z.1.2) hsideJ
    (fun z => (g z.1.1)⁻¹) hg₂
  have hlhs := h₂.algebra.mul _ _ hcJ hlift
  have hrhs := h₂.algebra.mul _ _ hlift hcK
  have heqW := Affine.Principal.equal_num hlhs hrhs
  refine (bit_and hsameSide heqW).congr fun z => ?_
  apply congrArg bit
  apply propext
  have hinj : Function.Injective (vector (q (e z.1.1)).ambient.2) :=
    Codec.nat.list.injective.comp (Affine.values_injective (axes _))
  rw [hinj.eq_iff]
  have hiff := vertexAction_iff (qVNum (q (e z.1.1)) z.1.2) (qVNum (q (e z.1.1)) z.2) (g z.1.1)⁻¹
  rw [hiff, ← qVNum_act, (qVNum (q (e z.1.1))).injective.eq_iff]
  rfl

/-- Observable vertex orbit size `vertexOrbitSize`. -/
theorem vertexOrbitSizeNum (h : Known Γ q)
    (v : ∀ i, Fin (qVCount (q i))) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => vertexOrbitSize (q i).aBasis.2 (q i).bBasis.2 (q i).gens (v i)) := by
  have ha := numberedVertexActionRAM h
  have hreps : PermList Γ (fun i =>
      (Sift.orbitReps (numberedVertexAction (q i).aBasis.2 (q i).bBasis.2) (v i) (q i).gens).map
        (q i).u) := by
    have heq (i) : Sift.stages (numberedVertexAction (q i).aBasis.2 (q i).bBasis.2) (v i)
        (q i).gens (qVCount (q i)) =
        Sift.orbitReps (numberedVertexAction (q i).aBasis.2 (q i).bBasis.2) (v i) (q i).gens := by
      rw [Sift.orbitReps, Fintype.card_fin]
    have hst := Seed.stages
      (fun i => numberedVertexAction (q i).aBasis.2 (q i).bBasis.2) v
      (fun i => (q i).u) (fun i => (q i).gens) h.degree ha.count h.labels
      (fun i => by
        rw [heq]
        simpa only [Fintype.card_fin] using
          Sift.orbitReps_length (numberedVertexAction (q i).aBasis.2 (q i).bBasis.2) (v i) (q i).gens)
      (ha.same v hv)
    exact Word.congr hst fun i => congrArg (fun l : List (G i) =>
      (Codec.permutation _).list.put (l.map (q i).u)) (heq i)
  exact Atom.Probe.count (l := fun i =>
      Sift.orbitReps (numberedVertexAction (q i).aBasis.2 (q i).bBasis.2) (v i) (q i).gens)
    (f := fun i => (q i).u) hreps

private theorem vertexAdj_iff {p : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] {P R : Family (ZMod p) G W} (x : W) (u v : Vertex P R) :
    (u.1 ≠ v.1 ∧ (if u.1 = .right then v.2.val.val * x * u.2.val.val
      else u.2.val.val * x * v.2.val.val) ≠ 0) ↔ vertexAdj P R x u v := by
  rcases u with ⟨_ | _, cu⟩ <;> rcases v with ⟨_ | _, cv⟩ <;>
    simp [vertexAdj, GI.Auxiliary.SingleExponential.Components.cut]

/-- Observable bit for adjacency `vertexAdj` between two numbered vertices. -/
theorem adjBit (h : Known Γ q)
    (u v : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (vertexAdj (q i).P (q i).R (q i).x.val
      (qVNum (q i) (u i)) (qVNum (q i) (v i)))) := by
  have hsu := vertexIsRightBit h u hu
  have hsv := vertexIsRightBit h v hv
  have hopp : Num Γ (fun i => bit ((qVNum (q i) (u i)).1 ≠ (qVNum (q i) (v i)).1)) := by
    refine (bit_not (First.Quartic.LabelScheme.bit_eq_num hsu hsv)).congr fun i => ?_
    apply congrArg bit
    apply propext
    cases (qVNum (q i) (u i)).1 <;> cases (qVNum (q i) (v i)).1 <;> simp [bit]
  have hcu := vertexCenterWord h u hu
  have hcv := vertexCenterWord h v hv
  have hcut : Word Γ (fun i => vector (q i).ambient.2
      (if (qVNum (q i) (u i)).1 = .right then
        (qVNum (q i) (v i)).2.val.val * (q i).x.val * (qVNum (q i) (u i)).2.val.val
      else
        (qVNum (q i) (u i)).2.val.val * (q i).x.val * (qVNum (q i) (v i)).2.val.val)) := by
    apply cases_word hsu
    · let e := @Subtype.val α (fun i => (qVNum (q i) (u i)).1 = .right)
      have ha := h.algebra.reindex e
      refine (ha.mul _ _ (ha.mul _ _ (hcv.reindex e) (h.source.reindex e))
        (hcu.reindex e)).congr fun i => ?_
      simp only [i.property, ↓reduceIte]
      rfl
    · let e := @Subtype.val α (fun i => (qVNum (q i) (u i)).1 ≠ .right)
      have ha := h.algebra.reindex e
      refine (ha.mul _ _ (ha.mul _ _ (hcu.reindex e) (h.source.reindex e))
        (hcv.reindex e)).congr fun i => ?_
      simp only [i.property, ↓reduceIte]
      rfl
  have hne : Num Γ (fun i => bit ((if (qVNum (q i) (u i)).1 = .right then
        (qVNum (q i) (v i)).2.val.val * (q i).x.val * (qVNum (q i) (u i)).2.val.val
      else
        (qVNum (q i) (u i)).2.val.val * (q i).x.val * (qVNum (q i) (v i)).2.val.val) ≠ 0)) := by
    refine (bit_not (Affine.Principal.equal_num hcut h.algebra.zero)).congr fun i => ?_
    apply congrArg bit
    apply propext
    have hinj : Function.Injective (vector (q i).ambient.2) :=
      Codec.nat.list.injective.comp (Affine.values_injective (axes _))
    exact not_congr hinj.eq_iff
  refine (bit_and hopp hne).congr fun i => ?_
  exact congrArg bit (propext (vertexAdj_iff (q i).x.val (qVNum (q i) (u i)) (qVNum (q i) (v i))))

end NetworkDisplay

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
