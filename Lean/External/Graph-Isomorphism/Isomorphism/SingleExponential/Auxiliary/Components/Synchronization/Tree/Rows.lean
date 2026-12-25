module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Rows
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Root
public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Pairs

@[expose] public section

/-!
# Level row spaces, success bits, and lifted/pullback `Listed` demands in RAM

Evaluates the joint node subalgebra `nodeAlg` and joint translated row spaces
`levelSourceSpace` / `levelTargetSpace` on any displayed deck `D` via
`CommonRAM.meet` over `D.rows A.action A.first j`, decides
`(deckLevel A D hJ).Successful A.rules q.gens` via `CommonRAM.run` and
`allFin`, and replays both `liftDemandDet` and `pullbackDemand` as `Listed`
families.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

section CastHelpers

private theorem eqAlgSubbasis {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {I : α → Type} {C : ∀ i, I i → Type} [∀ i c, Ring (C i c)]
    [∀ i c, Algebra (ZMod (p i)) (C i c)]
    (b : ∀ i (c : I i), IndexedBasis (ZMod (p i)) (C i c))
    {c₁ c₂ : ∀ i, I i} (e : ∀ i, c₁ i = c₂ i)
    {K : ∀ i, Subalgebra (ZMod (p i)) (C i (c₁ i))}
    (hK : Subbasis Γ (fun i => (b i (c₁ i)).2) (fun i => (K i).toSubmodule)) :
    Subbasis Γ (fun i => (b i (c₂ i)).2)
      (fun i => ((K i).map (eqAlg (F := ZMod (p i)) (e i)).toAlgHom).toSubmodule) := by
  have heq : c₁ = c₂ := funext e
  subst heq
  have hm : (fun i => ((K i).map (eqAlg (F := ZMod (p i)) (e i)).toAlgHom).toSubmodule) =
      fun i => (K i).toSubmodule := by
    funext i
    ext x
    change x ∈ (K i).map AlgEquiv.refl.toAlgHom ↔ x ∈ K i
    simp
  rw [hm]
  exact hK

private theorem eqUnitWord {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {I : α → Type} {C : ∀ i, I i → Type} [∀ i c, Ring (C i c)]
    [∀ i c, Algebra (ZMod (p i)) (C i c)]
    (b : ∀ i (c : I i), IndexedBasis (ZMod (p i)) (C i c))
    {c₁ c₂ : ∀ i, I i} (e : ∀ i, c₁ i = c₂ i)
    {u : ∀ i, (C i (c₁ i))ˣ}
    (hu : Word Γ (fun i => vector (b i (c₁ i)).2 (u i).val)) :
    Word Γ (fun i => vector (b i (c₂ i)).2 (eqUnit (F := ZMod (p i)) (e i) (u i)).val) := by
  have heq : c₁ = c₂ := funext e
  subst heq
  exact hu

end CastHelpers

section DeckRowsRAM

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    {D : ∀ i, Deck (G i)}

/-- Canonical subbasis of `(deckLevel A D hJ).nodeAlg A.rules j` via `CommonRAM.meet`. -/
theorem nodeAlgSubbasis (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hJ : ∀ i, (D i).J ≤ centerStab (A i))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Subbasis Γ (fun i => ((q i).localBasis d (deckCenter (A i) (D i) (j i))).2)
      (fun i => ((deckLevel (A i) (D i) (hJ i)).nodeAlg (A i).rules (j i)).toSubmodule) := by
  have hctr := deckCenterWord h disp j hj
  have corner := h.known.toView.localCorner d (fun i => deckCenter (A i) (D i) (j i)) hctr
  have heq : (fun i => ((deckLevel (A i) (D i) (hJ i)).nodeAlg (A i).rules (j i)).toSubmodule) =
      fun i => ⨅ r : Fin ((D i).rows (A i).action (A i).first (j i)).length,
        (localAlg (A i).rules ((D i).subset (A i).action (A i).first (j i))
          (fun _ hz => deckCenter_subset (A i) (hJ i) (j i) hz)
          (((D i).rows (A i).action (A i).first (j i)).get r)
          (((D i).mem_rows (A i).action (A i).first (j i) _).mp (List.get_mem _ r))).toSubmodule :=
    funext fun i => nodeAlg_eq_iInf_rows (A i) (D i) (hJ i) (j i)
  rw [heq]
  refine CommonRAM.meet ⟨corner.algebra.prime, corner.algebra.size⟩
    (h.action.row_count disp (fun i => (A i).first) (Num.const Γ 0) j) ?_
  intro β Δ e inc r hr
  have hz := (h.action.weaken inc).row (disp.weaken inc)
    (fun i => (A (e i)).first) (Num.const _ 0) (fun i => j (e i)) (hj.weaken inc) r hr
  have lrow := h.leaf inc
    (fun i => ((D (e i)).rows (A (e i)).action (A (e i)).first (j (e i))).get (r i)) hz
  exact eqAlgSubbasis (fun i c => (q (e i)).localBasis d c)
    (fun i => deckCenter_subset (A (e i)) (hJ (e i)) (j (e i))
      (((D (e i)).mem_rows (A (e i)).action (A (e i)).first (j (e i)) _).mp (List.get_mem _ (r i))))
    lrow.kernel

/-- Canonical subbasis of `Synchronization.space` for any observable leaf-unit family `v`. -/
theorem levelSpaceSubbasis (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hJ : ∀ i, (D i).J ≤ centerStab (A i))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))
    (v : ∀ i (z : (A i).Index), (Corner ((A i).c z))ˣ)
    (hv : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ z : ∀ i, (A (e i)).Index, Num Δ (fun i => (z i).val) →
        Word Δ (fun i => vector ((q (e i)).localBasis d ((A (e i)).c (z i))).2
          (v (e i) (z i)).val)) :
    Subbasis Γ (fun i => ((q i).localBasis d (deckCenter (A i) (D i) (j i))).2)
      (fun i => Synchronization.space (A i).rules ((D i).subset (A i).action (A i).first (j i))
        (fun _ hz => deckCenter_subset (A i) (hJ i) (j i) hz) (fun z _ => v i z)) := by
  have hctr := deckCenterWord h disp j hj
  have corner := h.known.toView.localCorner d (fun i => deckCenter (A i) (D i) (j i)) hctr
  have heq : (fun i => Synchronization.space (A i).rules
        ((D i).subset (A i).action (A i).first (j i))
        (fun _ hz => deckCenter_subset (A i) (hJ i) (j i) hz) (fun z _ => v i z)) =
      fun i => ⨅ r : Fin ((D i).rows (A i).action (A i).first (j i)).length,
        translatedSpace
          (localAlg (A i).rules ((D i).subset (A i).action (A i).first (j i))
            (fun _ hz => deckCenter_subset (A i) (hJ i) (j i) hz)
            (((D i).rows (A i).action (A i).first (j i)).get r)
            (((D i).mem_rows (A i).action (A i).first (j i) _).mp (List.get_mem _ r)))
          (eqUnit (F := ZMod (p i))
            (deckCenter_subset (A i) (hJ i) (j i)
              (((D i).mem_rows (A i).action (A i).first (j i) _).mp (List.get_mem _ r)))
            (v i (((D i).rows (A i).action (A i).first (j i)).get r))) :=
    funext fun i => levelSpace_eq_iInf_rows (A i) (D i) (hJ i) (j i) (v i)
  rw [heq]
  refine CommonRAM.meet ⟨corner.algebra.prime, corner.algebra.size⟩
    (h.action.row_count disp (fun i => (A i).first) (Num.const Γ 0) j) ?_
  intro β Δ e inc r hr
  have hz := (h.action.weaken inc).row (disp.weaken inc)
    (fun i => (A (e i)).first) (Num.const _ 0) (fun i => j (e i)) (hj.weaken inc) r hr
  have lrow := h.leaf inc
    (fun i => ((D (e i)).rows (A (e i)).action (A (e i)).first (j (e i))).get (r i)) hz
  have hK := eqAlgSubbasis (fun i c => (q (e i)).localBasis d c)
    (fun i => deckCenter_subset (A (e i)) (hJ (e i)) (j (e i))
      (((D (e i)).mem_rows (A (e i)).action (A (e i)).first (j (e i)) _).mp (List.get_mem _ (r i))))
    lrow.kernel
  have hu := eqUnitWord (fun i c => (q (e i)).localBasis d c)
    (fun i => deckCenter_subset (A (e i)) (hJ (e i)) (j (e i))
      (((D (e i)).mem_rows (A (e i)).action (A (e i)).first (j (e i)) _).mp (List.get_mem _ (r i))))
    (hv inc _ hz)
  have hctr' := deckCenterWord (h.weaken inc) (disp.weaken inc) (fun i => j (e i)) (hj.weaken inc)
  have corner' := (h.known.toView.weaken inc).localCorner d
    (fun i => deckCenter (A (e i)) (D (e i)) (j (e i))) hctr'
  exact Subfields.translatedSubbasis corner'.algebra hK _ hu

/-- Execute `levelSourceFind` via `CommonRAM.run`. -/
theorem levelSourceCode (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hJ : ∀ i, (D i).J ≤ centerStab (A i))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => unitCode ((q i).localBasis d (deckCenter (A i) (D i) (j i))).2
      (levelSourceFind (A i) ((q i).localBasis d) (D i) (hJ i) (j i) (g i))) := by
  have hctr := deckCenterWord h disp j hj
  have corner := h.known.toView.localCorner d (fun i => deckCenter (A i) (D i) (j i)) hctr
  exact CommonRAM.run corner.algebra (nodeAlgSubbasis h disp hJ j hj)
    (levelSpaceSubbasis h disp hJ j hj (fun i z => (A i).rules.U z (g i))
      (fun inc z hz => h.label inc z hz (fun i => g _) (Word.weaken hg inc)))

/-- Execute `levelTargetFind` via `CommonRAM.run`. -/
theorem levelTargetCode (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hJ : ∀ i, (D i).J ≤ centerStab (A i))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => unitCode ((q i).localBasis d (deckCenter (A i) (D i) (j i))).2
      (levelTargetFind (A i) ((q i).localBasis d) (D i) (hJ i) (j i))) := by
  have hctr := deckCenterWord h disp j hj
  have corner := h.known.toView.localCorner d (fun i => deckCenter (A i) (D i) (j i)) hctr
  exact CommonRAM.run corner.algebra (nodeAlgSubbasis h disp hJ j hj)
    (levelSpaceSubbasis h disp hJ j hj (fun i z => (A i).rules.V z)
      (fun inc z hz => (h.leaf inc z hz).transfer))

/-- Observable bit for existence of a simultaneous source unit at `(j, g)`. -/
theorem levelSourceBit (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hJ : ∀ i, (D i).J ≤ centerStab (A i))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Num Γ (fun i => bit (∃ u, (deckLevel (A i) (D i) (hJ i)).nodeSource (A i).rules (j i) (g i) u)) :=
  (BasisRAM.present (levelSourceCode h disp hJ j hj g hg)).congr fun i =>
    congrArg bit (propext (levelSourceFind_isSome (A i) ((q i).localBasis d) (D i) (hJ i) (j i) (g i)))

/-- Observable bit for existence of a simultaneous target unit at `j`. -/
theorem levelTargetBit (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hJ : ∀ i, (D i).J ≤ centerStab (A i))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (∃ v, (deckLevel (A i) (D i) (hJ i)).nodeTarget (A i).rules (j i) 1 v)) :=
  (BasisRAM.present (levelTargetCode h disp hJ j hj)).congr fun i =>
    congrArg bit (propext (levelTargetFind_isSome (A i) ((q i).localBasis d) (D i) (hJ i) (j i)))

/-- Observable bit testing `(deckLevel A D hJ).Successful A.rules q.gens`. -/
theorem deckLevelSuccessfulBit (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hJ : ∀ i, (D i).J ≤ centerStab (A i)) :
    Num Γ (fun i => bit ((deckLevel (A i) (D i) (hJ i)).Successful (A i).rules (q i).gens)) := by
  let m := fun i => (D i).size
  have htgt := allFin
    (P := fun i (j : Fin (m i)) =>
      ∃ v, (deckLevel (A i) (D i) (hJ i)).nodeTarget (A i).rules j 1 v)
    disp.size
    (levelTargetBit (h.liftFin m) (disp.liftFin m) (fun z => hJ z.1) Sigma.snd (Num.finIndex Γ m))
  let gl := fun z : Σ i, Fin (m i) => (q z.1).gens.length
  have hgl : Num (Γ.bindFin m) gl :=
    Atom.Probe.count (l := fun z : Σ i, Fin (m i) => (q z.1).gens)
      (f := fun z => (q z.1).u) (h.liftFin m).known.labels
  have hge := Atom.Probe.entries (l := fun z : Σ i, Fin (m i) => (q z.1).gens)
    (f := fun z => (q z.1).u) (h.liftFin m).known.labels (h.liftFin m).known.degree
  have hsrc_j := allFin
    (P := fun (z : Σ i, Fin (m i)) (k : Fin (gl z)) =>
      ∃ u, (deckLevel (A z.1) (D z.1) (hJ z.1)).nodeSource (A z.1).rules z.2
        ((q z.1).gens.get k) u)
    hgl
    (levelSourceBit ((h.liftFin m).liftFin gl) ((disp.liftFin m).liftFin gl)
      (fun w => hJ w.1.1) (fun w => w.1.2) ((Num.finIndex Γ m).liftFin gl)
      (fun w => (q w.1.1).gens.get w.2) hge)
  have hsrc := allFin
    (P := fun i (j : Fin (m i)) =>
      ∀ k : Fin (q i).gens.length,
        ∃ u, (deckLevel (A i) (D i) (hJ i)).nodeSource (A i).rules j ((q i).gens.get k) u)
    disp.size hsrc_j
  refine (bit_and hsrc htgt).congr fun i => congrArg bit (propext ?_)
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨fun j g hg => ?_, ht⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hg
    exact hs j k
  · intro hsucc
    exact ⟨fun j k => hsucc.source j _ (List.get_mem _ k), hsucc.target⟩

/-- Physical replay of `liftDemandDet` as a `Listed` family on `D`. -/
theorem listedLiftDemandDet (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hJ : ∀ i, (D i).J ≤ centerStab (A i))
    (hs : ∀ i, (deckLevel (A i) (D i) (hJ i)).Successful (A i).rules (q i).gens) :
    Listed Γ q d (fun i => liftDemandDet (A i) ((q i).localBasis d)
      (q i).gens (q i).top (D i) (hJ i) (hs i)) where
  known := h.known
  action := disp.shown
  leaf {_β _Δ e} inc j hj := by
    have h' := h.weaken inc
    have d' := disp.weaken inc
    have hJ' : ∀ i, (D (e i)).J ≤ centerStab (A (e i)) := fun i => hJ (e i)
    exact ⟨deckCenterWord h' d' j hj,
      nodeAlgSubbasis h' d' hJ' j hj,
      BasisRAM.value (levelTargetCode h' d' hJ' j hj)
        (fun i => liftV (A (e i)) ((q (e i)).localBasis d) (q (e i)).gens (D (e i))
          (hJ (e i)) (hs (e i)) (j i))
        (fun i => (Option.some_get _).symm)⟩
  label {_β _Δ e} inc j hj g hg := by
    have h' := h.weaken inc
    have d' := disp.weaken inc
    have hJ' : ∀ i, (D (e i)).J ≤ centerStab (A (e i)) := fun i => hJ (e i)
    exact BasisRAM.value (levelSourceCode h' d' hJ' j hj g hg)
      (fun i => liftU (A (e i)) ((q (e i)).localBasis d) (q (e i)).gens (q (e i)).top (D (e i))
        (hJ (e i)) (hs (e i)) (j i) (g i))
      (fun i => (Option.some_get _).symm)

/-- Physical replay of `pullbackDemand` as a `Listed` family on `D` (with `D.J ≤ leafStab A`). -/
theorem listedPullbackDemand (h : Listed Γ q d A)
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (hK : ∀ i, (D i).J ≤ leafStab (A i)) :
    Listed Γ q d (fun i => pullbackDemand (A i) (D i) (hK i)) where
  known := h.known
  action := disp.shown
  leaf {_β _Δ e} inc w hw := by
    have l := h.leaf inc (fun i => leafOf (A (e i)) (D (e i)) (w i))
      ((h.action.weaken inc).origin (disp.weaken inc)
        (fun i => (A (e i)).first) (Num.const _ 0) w hw)
    exact ⟨l.center, l.kernel, l.transfer⟩
  label {_β _Δ e} inc w hw g hg :=
    h.label inc (fun i => leafOf (A (e i)) (D (e i)) (w i))
      ((h.action.weaken inc).origin (disp.weaken inc)
        (fun i => (A (e i)).first) (Num.const _ 0) w hw) g hg

end DeckRowsRAM

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
