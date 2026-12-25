module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Display

@[expose] public section

/-!
# Displayed edge maps and costs

Render the algebra map and the cost of one oriented edge.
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

section EdgeArc

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

/-- Forward rectangle identification `edge` as a `BasisRAM.Map`. -/
theorem forwardEdgeMap (h : Known Γ q) (hf : ∀ i, (q i).full)
    (z : ∀ i, (q i).Address) (hz : Marked Γ q z)
    (nz : ∀ i, GI.Auxiliary.SingleExponential.Components.cut (q i).P (q i).R (z i) (q i).x.val ≠ 0) :
    BasisRAM.Map Γ (fun i => ((q i).leftFactor (z i)).2)
      (fun i => ((q i).rightFactor (z i)).2)
      (fun i => (edge (hf i) (nz i)).toLinearMap) := by
  have hpre := hz.pre h.toView
  have hpost := hz.post h.toView
  let n := fun i => ((q i).leftFactor (z i)).1
  refine ⟨hpre.source, hpost.source, hpre.source.collect _ _ ?_⟩
  have h1 := (hpre.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)
  have h2 : Word (Γ.bindFin n) (fun x =>
      vector (q x.1).ambient.2
        (Endpoints.post (q x.1).P (q x.1).R (q x.1).x.val (z x.1)
          (edge (hf x.1) (nz x.1) (((q x.1).leftFactor (z x.1)).2 x.2)))) :=
    h1.congr fun x => congrArg (vector (q x.1).ambient.2) (edge_apply (hf x.1) (nz x.1) _)
  exact (hpost.liftFin n).back (fun x => post_injective (hf x.1) (nz x.1)) _ h2

/-- Reverse rectangle identification `(edge).symm` as a `BasisRAM.Map`. -/
theorem reverseEdgeMap (h : Known Γ q) (hf : ∀ i, (q i).full)
    (z : ∀ i, (q i).Address) (hz : Marked Γ q z)
    (nz : ∀ i, GI.Auxiliary.SingleExponential.Components.cut (q i).P (q i).R (z i) (q i).x.val ≠ 0) :
    BasisRAM.Map Γ (fun i => ((q i).rightFactor (z i)).2)
      (fun i => ((q i).leftFactor (z i)).2)
      (fun i => (edge (hf i) (nz i)).symm.toLinearMap) := by
  have hpre := hz.pre h.toView
  have hpost := hz.post h.toView
  let n := fun i => ((q i).rightFactor (z i)).1
  refine ⟨hpost.source, hpre.source, hpost.source.collect _ _ ?_⟩
  have h1 := (hpost.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)
  have h2 : Word (Γ.bindFin n) (fun x =>
      vector (q x.1).ambient.2
        (Endpoints.pre (q x.1).P (q x.1).R (q x.1).x.val (z x.1)
          ((edge (hf x.1) (nz x.1)).symm (((q x.1).rightFactor (z x.1)).2 x.2)))) :=
    h1.congr fun x => by
      have happ := edge_apply (hf x.1) (nz x.1)
        ((edge (hf x.1) (nz x.1)).symm (((q x.1).rightFactor (z x.1)).2 x.2))
      rw [AlgEquiv.apply_symm_apply] at happ
      exact congrArg (vector (q x.1).ambient.2) happ.symm
  exact (hpre.liftFin n).back (fun x => pre_injective (hf x.1) (nz x.1)) _ h2

variable [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]

/-- Forward edge cost `(bridge full nz w).cost t g` in right-corner coordinates. -/
theorem forwardEdgeCost (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (z : ∀ i, (q i).Address) (hz : Marked Γ q z)
    (nz : ∀ i, GI.Auxiliary.SingleExponential.Components.cut (q i).P (q i).R (z i) (q i).x.val ≠ 0)
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector ((q i).rightFactor (z i)).2
      ((bridge (hf i) (nz i) ((q i).witnesses (he i))).cost t (g i)).val) := by
  have hsrc := h.toPresented.src he hz g hg
  have hpair : Matrices Γ q (fun i =>
      witnesses ((q i).witnesses (he i)) (z i) t (g i)) := by
    cases t
    · exact hsrc
    · have hlp := h.atLabel .right g hg
      have hlr := h.atLabel .left g hg
      have hlpI := BasisRAM.inverse h.algebra (fun i => (q i).P.lift (g i)) hlp
      have hlrI := BasisRAM.inverse h.algebra (fun i => (q i).R.lift (g i)) hlr
      have hz' : Marked Γ q (fun i => (motion (q i).P (q i).R).act (z i) (g i)) := by
        refine ⟨(h.algebra.mul _ _ (h.algebra.mul _ _ hlrI hz.left) hlr).congr fun i => ?_,
          (h.algebra.mul _ _ (h.algebra.mul _ _ hlpI hz.right) hlp).congr fun i => ?_⟩
        · exact congrArg (vector (q i).ambient.2)
            ((q i).R.moved ((q i).R.base (g i)) (z i).1).symm
        · exact congrArg (vector (q i).ambient.2)
            ((q i).P.moved ((q i).P.base (g i)) (z i).2).symm
      have htgt := h.toPresented.tgt he hz'
      exact ⟨h.algebra.mul _ _ hsrc.1 htgt.1, h.algebra.mul _ _ hsrc.2 htgt.2⟩
  have hpass (i) := witnesses_pass ((q i).witnesses (he i)) (z i) t (g i)
  have hR := h.correction .left (z := fun i => (z i).1) hz.left g hg
    (fun i => (witnesses ((q i).witnesses (he i)) (z i) t (g i)).2) hpair.2
    (fun i => (hpass i).left)
  have hP := h.correction .right (z := fun i => (z i).2) hz.right g hg
    (fun i => (witnesses ((q i).witnesses (he i)) (z i) t (g i)).1) hpair.1
    (fun i => (hpass i).right)
  have hfmap := forwardEdgeMap h hf z hz nz
  have himg := hfmap.apply _ hR
  have hrcorner := hz.rightCorner h.toView
  have himgInv := BasisRAM.inverse hrcorner.algebra
    (fun i => Arc.unitMap (edge (hf i) (nz i)) ((q i).R.correction (z i).1 (hpass i).left)) himg
  exact hrcorner.algebra.mul _ _ himgInv hP

private theorem edgeArcMap_rl (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (cu : ∀ i, (q i).P.Center) (cv : ∀ i, (q i).R.Center)
    (u v : ∀ i, Vertex (q i).P (q i).R)
    (hu : ∀ i, u i = ⟨.right, cu i⟩) (hv : ∀ i, v i = ⟨.left, cv i⟩)
    (hcu : Word Γ (fun i => vector (q i).ambient.2 (u i).2.val.val))
    (hcv : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val))
    (hadj : ∀ i, (qNet (q i) (hf i) (he i)).adj (u i) (v i)) :
    Word Γ (fun i => BasisRAM.columns (qVBasis (q i) (u i)).2 (qVBasis (q i) (v i)).2
      ((qNet (q i) (hf i) (he i)).arc (hadj i)).map.toLinearMap) := by
  have hueq : u = fun i => ⟨.right, cu i⟩ := funext hu
  have hveq : v = fun i => ⟨.left, cv i⟩ := funext hv
  subst hueq; subst hveq
  exact (reverseEdgeMap h hf (fun i => (cv i, cu i)) ⟨hcv, hcu⟩ hadj).images

private theorem edgeArcMap_lr (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (cu : ∀ i, (q i).R.Center) (cv : ∀ i, (q i).P.Center)
    (u v : ∀ i, Vertex (q i).P (q i).R)
    (hu : ∀ i, u i = ⟨.left, cu i⟩) (hv : ∀ i, v i = ⟨.right, cv i⟩)
    (hcu : Word Γ (fun i => vector (q i).ambient.2 (u i).2.val.val))
    (hcv : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val))
    (hadj : ∀ i, (qNet (q i) (hf i) (he i)).adj (u i) (v i)) :
    Word Γ (fun i => BasisRAM.columns (qVBasis (q i) (u i)).2 (qVBasis (q i) (v i)).2
      ((qNet (q i) (hf i) (he i)).arc (hadj i)).map.toLinearMap) := by
  have hueq : u = fun i => ⟨.left, cu i⟩ := funext hu
  have hveq : v = fun i => ⟨.right, cv i⟩ := funext hv
  subst hueq; subst hveq
  exact (forwardEdgeMap h hf (fun i => (cu i, cv i)) ⟨hcu, hcv⟩ hadj).images

private theorem adj_opp_left {p : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] {P R : Family (ZMod p) G W} {x : W}
    {u v : Vertex P R} (hadj : vertexAdj P R x u v) (hu : u.1 = .right) : v.1 = .left := by
  rcases u with ⟨_ | _, _⟩ <;> rcases v with ⟨_ | _, _⟩ <;> simp_all [vertexAdj]

private theorem adj_opp_right {p : ℕ} [Fact p.Prime] {G W : Type} [Group G]
    [Ring W] [Algebra (ZMod p) W] {P R : Family (ZMod p) G W} {x : W}
    {u v : Vertex P R} (hadj : vertexAdj P R x u v) (hu : u.1 ≠ .right) :
    u.1 = .left ∧ v.1 = .right := by
  rcases u with ⟨_ | _, _⟩ <;> rcases v with ⟨_ | _, _⟩ <;> simp_all [vertexAdj]

/-- Single-edge `N.arc e` algebra equivalence as a `BasisRAM.Map` on abstract vertices. -/
theorem edgeArcMap (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (u v : ∀ i, Vertex (q i).P (q i).R)
    (hsu : Num Γ (fun i => bit ((u i).1 = .right)))
    (hsv : Num Γ (fun i => bit ((v i).1 = .right)))
    (hcu : Word Γ (fun i => vector (q i).ambient.2 (u i).2.val.val))
    (hcv : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val))
    (hadj : ∀ i, (qNet (q i) (hf i) (he i)).adj (u i) (v i)) :
    BasisRAM.Map Γ
      (fun i => (qVBasis (q i) (u i)).2)
      (fun i => (qVBasis (q i) (v i)).2)
      (fun i => ((qNet (q i) (hf i) (he i)).arc (hadj i)).map.toLinearMap) := by
  have hs1 := vertexCornerRing h u hsu hcu
  have hs2 := vertexCornerRing h v hsv hcv
  refine ⟨⟨hs1.prime, hs1.size⟩, ⟨hs2.prime, hs2.size⟩, ?_⟩
  apply cases_word hsu
  · let e := @Subtype.val α (fun i => (u i).1 = .right)
    have hvL : ∀ i : Subtype (fun i => (u i).1 = .right), (v (e i)).1 = .left :=
      fun i => adj_opp_left (hadj (e i)) i.property
    exact edgeArcMap_rl (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
      (fun i => hf (e i)) (fun i => he (e i))
      (fun i => vertexAs (u (e i)) i.property) (fun i => vertexAs (v (e i)) (hvL i))
      (fun i => u (e i)) (fun i => v (e i))
      (fun i => vertexAs_eq (u (e i)) i.property) (fun i => vertexAs_eq (v (e i)) (hvL i))
      (hcu.reindex e) (hcv.reindex e) (fun i => hadj (e i))
  · let e := @Subtype.val α (fun i => (u i).1 ≠ .right)
    have huL : ∀ i : Subtype (fun i => (u i).1 ≠ .right), (u (e i)).1 = .left :=
      fun i => (adj_opp_right (hadj (e i)) i.property).1
    have hvR : ∀ i : Subtype (fun i => (u i).1 ≠ .right), (v (e i)).1 = .right :=
      fun i => (adj_opp_right (hadj (e i)) i.property).2
    exact edgeArcMap_lr (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
      (fun i => hf (e i)) (fun i => he (e i))
      (fun i => vertexAs (u (e i)) (huL i)) (fun i => vertexAs (v (e i)) (hvR i))
      (fun i => u (e i)) (fun i => v (e i))
      (fun i => vertexAs_eq (u (e i)) (huL i)) (fun i => vertexAs_eq (v (e i)) (hvR i))
      (hcu.reindex e) (hcv.reindex e) (fun i => hadj (e i))

private theorem edgeArcCost_rl (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (cu : ∀ i, (q i).P.Center) (cv : ∀ i, (q i).R.Center)
    (u v : ∀ i, Vertex (q i).P (q i).R)
    (hu : ∀ i, u i = ⟨.right, cu i⟩) (hv : ∀ i, v i = ⟨.left, cv i⟩)
    (hcu : Word Γ (fun i => vector (q i).ambient.2 (u i).2.val.val))
    (hcv : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val))
    (hadj : ∀ i, (qNet (q i) (hf i) (he i)).adj (u i) (v i))
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (qVBasis (q i) (v i)).2
      (((qNet (q i) (hf i) (he i)).arc (hadj i)).cost t (g i)).val) := by
  have hueq : u = fun i => ⟨.right, cu i⟩ := funext hu
  have hveq : v = fun i => ⟨.left, cv i⟩ := funext hv
  subst hueq; subst hveq
  have hfc := forwardEdgeCost h hf he (fun i => (cv i, cu i)) ⟨hcv, hcu⟩ hadj t g hg
  have hrc := (⟨hcv, hcu⟩ : Marked Γ q (fun i => (cv i, cu i))).rightCorner h.toView
  have hinv := BasisRAM.inverse hrc.algebra
    (fun i => (bridge (hf i) (hadj i) ((q i).witnesses (he i))).cost t (g i)) hfc
  have hrev := reverseEdgeMap h hf (fun i => (cv i, cu i)) ⟨hcv, hcu⟩ hadj
  exact hrev.apply _ hinv

private theorem edgeArcCost_lr (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (cu : ∀ i, (q i).R.Center) (cv : ∀ i, (q i).P.Center)
    (u v : ∀ i, Vertex (q i).P (q i).R)
    (hu : ∀ i, u i = ⟨.left, cu i⟩) (hv : ∀ i, v i = ⟨.right, cv i⟩)
    (hcu : Word Γ (fun i => vector (q i).ambient.2 (u i).2.val.val))
    (hcv : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val))
    (hadj : ∀ i, (qNet (q i) (hf i) (he i)).adj (u i) (v i))
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (qVBasis (q i) (v i)).2
      (((qNet (q i) (hf i) (he i)).arc (hadj i)).cost t (g i)).val) := by
  have hueq : u = fun i => ⟨.left, cu i⟩ := funext hu
  have hveq : v = fun i => ⟨.right, cv i⟩ := funext hv
  subst hueq; subst hveq
  exact forwardEdgeCost h hf he (fun i => (cu i, cv i)) ⟨hcu, hcv⟩ hadj t g hg

/-- Single-edge `N.arc e` cost `(N.arc e).cost t g` on abstract vertices. -/
theorem edgeArcCost (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (u v : ∀ i, Vertex (q i).P (q i).R)
    (hsu : Num Γ (fun i => bit ((u i).1 = .right)))
    (hcu : Word Γ (fun i => vector (q i).ambient.2 (u i).2.val.val))
    (hcv : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val))
    (hadj : ∀ i, (qNet (q i) (hf i) (he i)).adj (u i) (v i))
    (t : Bool) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (qVBasis (q i) (v i)).2
      (((qNet (q i) (hf i) (he i)).arc (hadj i)).cost t (g i)).val) := by
  apply cases_word hsu
  · let e := @Subtype.val α (fun i => (u i).1 = .right)
    have hvL : ∀ i : Subtype (fun i => (u i).1 = .right), (v (e i)).1 = .left :=
      fun i => adj_opp_left (hadj (e i)) i.property
    exact edgeArcCost_rl (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
      (fun i => hf (e i)) (fun i => he (e i))
      (fun i => vertexAs (u (e i)) i.property) (fun i => vertexAs (v (e i)) (hvL i))
      (fun i => u (e i)) (fun i => v (e i))
      (fun i => vertexAs_eq (u (e i)) i.property) (fun i => vertexAs_eq (v (e i)) (hvL i))
      (hcu.reindex e) (hcv.reindex e) (fun i => hadj (e i)) t (fun i => g (e i)) (hg.reindex e)
  · let e := @Subtype.val α (fun i => (u i).1 ≠ .right)
    have huL : ∀ i : Subtype (fun i => (u i).1 ≠ .right), (u (e i)).1 = .left :=
      fun i => (adj_opp_right (hadj (e i)) i.property).1
    have hvR : ∀ i : Subtype (fun i => (u i).1 ≠ .right), (v (e i)).1 = .right :=
      fun i => (adj_opp_right (hadj (e i)) i.property).2
    exact edgeArcCost_lr (h.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
      (fun i => hf (e i)) (fun i => he (e i))
      (fun i => vertexAs (u (e i)) (huL i)) (fun i => vertexAs (v (e i)) (hvR i))
      (fun i => u (e i)) (fun i => v (e i))
      (fun i => vertexAs_eq (u (e i)) (huL i)) (fun i => vertexAs_eq (v (e i)) (hvR i))
      (hcu.reindex e) (hcv.reindex e) (fun i => hadj (e i)) t (fun i => g (e i)) (hg.reindex e)

end EdgeArc

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
