module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Root
public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Orbit
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Rows
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Root stabilizers, incidence counts, and deck projections in RAM

Displays the compressed generator lists `rootLeafGens` and `rootCenterGens`,
computes the root center count `(centerStab A).index` and incidence
`(leafStab A).relIndex (centerStab A)`, and packages equivariant projections
between displayed coset decks as `ProjMap`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

section ProjMapSec

variable {α β : Type} {Γ : Context α} {Δ : Context β}

/-- Observable projection between two numbered finite index families. -/
structure ProjMap (Γ : Context α) {n m : α → ℕ} (f : ∀ i, Fin (n i) → Fin (m i)) : Prop where
  eval : ∀ {γ : Type} {Θ : Context γ} {e : γ → α}, Inclusion Γ Θ e →
    ∀ z : ∀ i, Fin (n (e i)), Num Θ (fun i => (z i).val) →
      Num Θ (fun i => (f (e i) (z i)).val)

namespace ProjMap

variable {n m : α → ℕ} {f : ∀ i, Fin (n i) → Fin (m i)} (h : ProjMap Γ f)
include h

theorem weaken {e : β → α} (u : Inclusion Γ Δ e) :
    ProjMap Δ (fun i => f (e i)) where
  eval v := h.eval (e := e ∘ _) ⟨v.port ∘ u.port, fun t i =>
    (v.value (u.port t) i).trans (u.value t _)⟩

theorem reindex (e : β → α) : ProjMap (Γ.reindex e) (fun i => f (e i)) :=
  h.weaken ⟨id, fun _ _ => rfl⟩

theorem apply (z : ∀ i, Fin (n i)) (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => (f i (z i)).val) :=
  h.eval (e := id) ⟨id, fun _ _ => rfl⟩ z hz

end ProjMap

/-- Every projection `proj D₁ D₂` between displayed decks is observable via `CoverRAM.Action.origin`. -/
theorem deckProjMap {s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {π : ∀ i, G i →* Perm (s i)} {D₁ D₂ : ∀ i, Deck (G i)}
    (d₁ : CoverRAM.Display Γ π D₁) (d₂ : CoverRAM.Display Γ π D₂) :
    ProjMap Γ (fun i => proj (D₁ i) (D₂ i)) where
  eval {_γ _Θ e} inc z hz :=
    (d₂.weaken inc).shown.origin (d₁.weaken inc)
      (fun i => deckBase (D₂ (e i))) (Num.const _ 0) z hz

end ProjMapSec

section RootRAM

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

/-- Raw Schreier stabilizer list of `A.first`. -/
theorem rootStabRawWord (h : Listed Γ q d A) :
    PermList Γ (fun i => (Sift.stabilizerList (A i).action (A i).first (q i).gens).map (q i).u) :=
  Subfields.stabilizerListWord h.action h.known.degree
    (fun i => (q i).gens) h.known.labels (fun i => (A i).first) (Num.const Γ 0)

/-- Compressed stabilizer generator list `rootLeafGens` of `leafStab A`. -/
theorem rootLeafGensWord (h : Listed Γ q d A) :
    PermList Γ (fun i => (rootLeafGens (A i) (q i).gens).map (q i).u) :=
  Word.congr ((rootStabRawWord h).compressed h.known.degree) fun i =>
    congrArg (Codec.permutation _).list.put
      (Window.compress_map (q i).u (q i).faithful groupMember_spec groupMember_spec _)

/-- Displayed permutation table for `rootStep` at leaf `j`. -/
theorem rootStepTable (h : Listed Γ q d A)
    (j : ∀ i, (A i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (q i).u (rootStep (A i) (q i).gens (q i).top (j i))) := by
  let P : α → Prop := fun i => (A i).c (j i) = (A i).c (A i).first
  apply cases_word (P := P) (Subfields.sameCenterBit h j (fun i => (A i).first) hj (Num.const Γ 0))
  · let e := @Subtype.val α P
    have h' := h.reindex e
    have hj' := hj.reindex e
    have hmov := h'.action.movement h'.known.degree
      (fun i => (q (e i)).gens) (fun i => (q (e i)).top) h'.known.labels
      (fun i => (A (e i)).trans) (fun i => (A (e i)).first) (fun i => j (e i))
      (Num.const _ 0) hj'
    refine hmov.1.congr fun i => ?_
    dsimp only [rootStep]
    rw [ite_eq_left i.property]
  · let e := @Subtype.val α (fun i => ¬ P i)
    have h' := h.reindex e
    refine (Scan.Table.identity h'.known.degree).congr fun i => ?_
    dsimp only [rootStep]
    rw [ite_eq_right i.property, map_one]

/-- Displayed list of extra center-fiber transporters `rootExtra`. -/
theorem rootExtraWord (h : Listed Γ q d A) :
    PermList Γ (fun i => (rootExtra (A i) (q i).gens (q i).top).map (q i).u) := by
  let n := fun i => (List.finRange (A i).n).length
  let t := fun i => (q i).u ∘ rootStep (A i) (q i).gens (q i).top
  have len : Num Γ n := h.action.count.congr fun _ => List.length_finRange.symm
  have hj : Num (Γ.bindFin n) (fun z => ((List.finRange (A z.1).n).get z.2).val) :=
    (Num.finIndex Γ n).congr fun _ => by rw [List.get_eq_getElem, List.getElem_finRange]; rfl
  have w := rootStepTable (h.liftFin n) (fun z => (List.finRange (A z.1).n).get z.2) hj
  apply Word.congr (Atom.Probe.mapTables (l := fun i => List.finRange (A i).n) t len w)
  intro i
  dsimp only [rootExtra]
  rw [List.map_map]

/-- Compressed stabilizer generator list `rootCenterGens` of `centerStab A`. -/
theorem rootCenterGensWord (h : Listed Γ q d A) :
    PermList Γ (fun i => (rootCenterGens (A i) (q i).gens (q i).top).map (q i).u) := by
  have hraw : PermList Γ (fun i =>
      (Sift.stabilizerList (A i).action (A i).first (q i).gens ++
        rootExtra (A i) (q i).gens (q i).top).map (q i).u) := by
    apply Word.congr ((rootStabRawWord h).append (rootExtraWord h))
    intro i
    simp only [List.map_append]
  exact Word.congr (hraw.compressed h.known.degree) fun i =>
    congrArg (Codec.permutation _).list.put
      (Window.compress_map (q i).u (q i).faithful groupMember_spec groupMember_spec _)

/-- Observable incidence count `(leafStab A).relIndex (centerStab A)`. -/
theorem rootIncidenceNum (h : Listed Γ q d A) :
    Num Γ (fun i => (leafStab (A i)).relIndex (centerStab (A i))) := by
  classical
  let n := fun i => (A i).n
  have hbit := Subfields.sameCenterBit (h.liftFin n) Sigma.snd
    (fun z => (A z.1).first) (Num.finIndex Γ n) (Num.const _ 0)
  apply (Num.sumFin h.action.count (f := fun i j => bit ((A i).c j = (A i).c (A i).first))
    hbit).congr
  intro i
  rw [← rootIncidence_eq (A i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : (A i).c j = (A i).c (A i).first <;> simp [bit, hc]

/-- Observable root center count `(centerStab A).index`. -/
theorem rootCentersNum (h : Listed Γ q d A) :
    Num Γ (fun i => (centerStab (A i)).index) :=
  (Atom.Prime.divide h.action.count (rootIncidenceNum h)).congr fun i => rootCenters_eq (A i)

/-- Ambient vector of `deckCenter A D j` for any displayed deck `D` and row `j`. -/
theorem deckCenterWord (h : Listed Γ q d A) {D : ∀ i, Deck (G i)}
    (disp : CoverRAM.Display Γ (fun i => (q i).u) D)
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (q i).ambient.2 (deckCenter (A i) (D i) (j i)).val.val) := by
  have horig := h.action.origin disp (fun i => (A i).first) (Num.const Γ 0) j hj
  have leaf := h.atRow (fun i => (D i).origin (A i).action (A i).first (j i)) horig
  exact leaf.center.congr fun i => by
    have hc : (A i).c ((D i).origin (A i).action (A i).first (j i)) =
        deckCenter (A i) (D i) (j i) :=
      (A i).rules.equivariance (A i).first ((D i).rep (j i))
    rw [hc]

end RootRAM

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
