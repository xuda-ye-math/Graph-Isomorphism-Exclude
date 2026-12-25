module

public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Tests
public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Center
public import Isomorphism.SingleExponential.Auxiliary.Components.Common.Spaces
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-!
# Simultaneous ordered-pair unit tests and witness slots in RAM

Given a listed demand, the intersected kernel and the intersected source
or target translated spaces at any same-center pair are computed in the
shared corner coordinates. Calling `CommonRAM.run` decides nonemptiness
and produces deterministic simultaneous witnesses. Scanning `Fin (n * n)`
decides `AllPairsPass` and locates the canonical failing or
unequal-kernel pair via `firstFin`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

section SubspaceHelpers

variable {α : Type} {Γ : Context α} {p m : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i)}

/-- Intersect two subspaces given by subbases in a common ring basis. -/
theorem interSubbasis (t : Shown Γ b)
    {S₁ S₂ : ∀ i, Submodule (ZMod (p i)) (A i)}
    (h₁ : Subbasis Γ b S₁) (h₂ : Subbasis Γ b S₂) :
    Subbasis Γ b (fun i => S₁ i ⊓ S₂ i) := by
  let S : ∀ i, Fin 2 → Submodule (ZMod (p i)) (A i) :=
    fun i k => if k.val = 0 then S₁ i else S₂ i
  have heq : (fun i => ⨅ k : Fin 2, S i k) = (fun i => S₁ i ⊓ S₂ i) := by
    funext i
    apply le_antisymm
    · exact le_inf (iInf_le (S i) ⟨0, by decide⟩) (iInf_le (S i) ⟨1, by decide⟩)
    · refine le_iInf fun k => ?_
      fin_cases k
      · exact inf_le_left
      · exact inf_le_right
  rw [← heq]
  refine CommonRAM.meet (S := S) t (Num.const Γ 2) ?_
  intro β Δ e f j hj
  let P : β → Prop := fun i => (j i).val = 0
  have hP : Num Δ (fun i => bit (P i)) := First.Quartic.LabelScheme.bit_eq_num hj (Num.const Δ 0)
  have h1' := h₁.weaken f
  have h2' := h₂.weaken f
  have hsz : Num Δ (fun i => (standardBasis (b (e i)) (S (e i) (j i))).1) := by
    apply cases_word hP
    · exact (h1'.source.size.reindex _).congr fun i => by
        have h0 : j i.1 = 0 := Fin.ext i.property
        dsimp only [Function.comp_apply]; rw [h0]; rfl
    · exact (h2'.source.size.reindex _).congr fun i => by
        have hne : (j i.1).val ≠ 0 := i.property
        have hlt : (j i.1).val < 2 := (j i.1).isLt
        have h1 : j i.1 = 1 := Fin.ext (by change (j i.1).val = 1; omega)
        dsimp only [Function.comp_apply]; rw [h1]; rfl
  have him : Word Δ (fun i => columns (standardBasis (b (e i)) (S (e i) (j i))).2
      (b (e i)) (S (e i) (j i)).subtype) := by
    apply cases_word hP
    · exact (h1'.images.reindex _).congr fun i => by
        have h0 : j i.1 = 0 := Fin.ext i.property
        dsimp only [Function.comp_apply]; rw [h0]; rfl
    · exact (h2'.images.reindex _).congr fun i => by
        have hne : (j i.1).val ≠ 0 := i.property
        have hlt : (j i.1).val < 2 := (j i.1).isLt
        have h1 : j i.1 = 1 := Fin.ext (by change (j i.1).val = 1; omega)
        dsimp only [Function.comp_apply]; rw [h1]; rfl
  exact ⟨⟨t.prime.weaken f, hsz⟩, t.weaken f, him⟩

/-- Subbasis of the right translate `translatedSpace K u` in a ring with visible multiplication. -/
theorem translatedSubbasis (h : Nonunit.Visible Γ b)
    {K : ∀ i, Subalgebra (ZMod (p i)) (A i)}
    (hK : Subbasis Γ b (fun i => (K i).toSubmodule))
    (u : ∀ i, (A i)ˣ) (hu : Word Γ (fun i => vector (b i) (u i).val)) :
    Subbasis Γ b (fun i => translatedSpace (K i) (u i)) := by
  have hinv := BasisRAM.inverse h u hu
  have r := CommonRAM.rightMult h (fun i => ((u i)⁻¹).val) hinv
  refine matching r hK _ ?_
  intro i
  rw [Submodule.range_subtype]
  rfl

/-- Comparing canonical subbasis matrices decides equality of two submodules. -/
theorem equalSubbasisBit {S₁ S₂ : ∀ i, Submodule (ZMod (p i)) (A i)}
    (h₁ : Subbasis Γ b S₁) (h₂ : Subbasis Γ b S₂) :
    Num Γ (fun i => bit (S₁ i = S₂ i)) := by
  apply (Affine.Principal.equal_num h₁.images h₂.images).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · intro heq
    have hlists : ((axes (standardBasis (b i) (S₁ i)).2).gens.map (S₁ i).subtype).map
        (Elimination.values (axes (b i)).tests) =
        ((axes (standardBasis (b i) (S₂ i)).2).gens.map (S₂ i).subtype).map
          (Elimination.values (axes (b i)).tests) :=
      Codec.nat.list.list.injective heq
    have hrows : (axes (standardBasis (b i) (S₁ i)).2).gens.map (S₁ i).subtype =
        (axes (standardBasis (b i) (S₂ i)).2).gens.map (S₂ i).subtype :=
      List.map_injective_iff.mpr (Affine.values_injective (axes (b i))) hlists
    have hspan (S : Submodule (ZMod (p i)) (A i)) :
        rowSpan (ZMod (p i)) ((axes (standardBasis (b i) S).2).gens.map S.subtype) = S := by
      rw [row_span_map, (axes _).spans, Submodule.map_top, Submodule.range_subtype]
    rw [← hspan (S₁ i), ← hspan (S₂ i), hrows]
  · intro heq
    rw [heq]

end SubspaceHelpers

section ListedPairs

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

/-- Observable bit deciding whether two leaves share the same center. -/
theorem sameCenterBit (h : Listed Γ q d A)
    (j k : ∀ i, (A i).Index)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit ((A i).c (j i) = (A i).c (k i))) := by
  have lj := h.atRow j hj
  have lk := h.atRow k hk
  apply (Affine.Principal.equal_num lj.center lk.center).congr
  intro i
  apply congrArg bit
  apply propext
  have hinj : Function.Injective (vector (q i).ambient.2) :=
    Codec.nat.list.injective.comp (Affine.values_injective (axes _))
  rw [hinj.eq_iff]
  exact ⟨fun e => Subtype.ext (Subtype.ext e), fun e => congrArg (fun z => z.val.val) e⟩

/-- Display the standard target anchor `targetAnchor (A i).rules (j i) (g i)` in corner coordinates. -/
theorem targetAnchorWord (h : Listed Γ q d A)
    (j : ∀ i, (A i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector ((q i).localBasis d ((A i).c (j i))).2
      (targetAnchor (A i).rules (j i) (g i)).val) := by
  let k := fun i => (A i).action.act (j i) (g i)
  have hk : Num Γ (fun i => (k i).val) := h.action.act j hj g hg
  have lj := h.atRow j hj
  have lk := h.atRow k hk
  have corner := h.known.toView.localCorner d (fun i => (A i).c (j i)) lj.center
  have hU := h.source j hj g hg
  have hV := lk.transfer
  have hpull := h.known.pull d lj.center lk.center g hg (fun i => (A i).rules.step (j i) (g i))
  have hsend := hpull.apply _ hV
  have hone : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity h.known.degree) fun i => by simp only [map_one]
  have htwist := h.known.twist d lj.center g (fun _ => 1) hg hone
    (fun i => (A i).rules.step (j i) (g i))
    (fun i => ((q i).side d).labels.act_one ((A i).c (k i)))
  exact corner.algebra.mul _ _ (corner.algebra.mul _ _ hU hsend) htwist

private theorem castSubbasis {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {I : α → Type} {C : ∀ i, I i → Type} [∀ i c, Ring (C i c)]
    [∀ i c, Algebra (ZMod (p i)) (C i c)]
    (b : ∀ i (c : I i), IndexedBasis (ZMod (p i)) (C i c))
    {c₁ c₂ : ∀ i, I i} (e : ∀ i, c₂ i = c₁ i)
    {K : ∀ i, Subalgebra (ZMod (p i)) (C i (c₂ i))}
    (hK : Subbasis Γ (fun i => (b i (c₂ i)).2) (fun i => (K i).toSubmodule)) :
    Subbasis Γ (fun i => (b i (c₁ i)).2)
      (fun i => (castSubalgebra (e i) (K i)).toSubmodule) := by
  have heq : c₂ = c₁ := funext e
  subst heq
  exact hK

private theorem castWord {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {I : α → Type} {C : ∀ i, I i → Type} [∀ i c, Ring (C i c)]
    [∀ i c, Algebra (ZMod (p i)) (C i c)]
    (b : ∀ i (c : I i), IndexedBasis (ZMod (p i)) (C i c))
    {c₁ c₂ : ∀ i, I i} (e : ∀ i, c₂ i = c₁ i)
    {u : ∀ i, (C i (c₂ i))ˣ}
    (hu : Word Γ (fun i => vector (b i (c₂ i)).2 (u i).val)) :
    Word Γ (fun i => vector (b i (c₁ i)).2 (castUnit (e i) (u i)).val) := by
  have heq : c₂ = c₁ := funext e
  subst heq
  exact hu

/-- Subbasis of the intersected pair kernel `pairK` in the common corner coordinates. -/
theorem pairKSubbasis (h : Listed Γ q d A)
    (r : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (r i).1.1.val)) (h2 : Num Γ (fun i => (r i).1.2.val)) :
    Subbasis Γ (fun i => ((q i).localBasis d (pairCenter (r i))).2)
      (fun i => (pairK (A i).rules (r i)).toSubmodule) := by
  have l1 := h.atRow (fun i => (r i).1.1) h1
  have l2 := h.atRow (fun i => (r i).1.2) h2
  have corner := h.known.toView.localCorner d (fun i => pairCenter (r i)) l1.center
  have hK2 := castSubbasis (fun i c => (q i).localBasis d c) (fun i => (r i).2.symm) l2.kernel
  have heq : (fun i => (pairK (A i).rules (r i)).toSubmodule) =
      fun i => ((A i).rules.K (r i).1.1).toSubmodule ⊓
        (castSubalgebra (r i).2.symm ((A i).rules.K (r i).1.2)).toSubmodule :=
    funext fun i => by ext x; rfl
  rw [heq]
  exact interSubbasis ⟨corner.algebra.prime, corner.algebra.size⟩ l1.kernel hK2

/-- Subbasis of `pairSourceSpace` in the common corner coordinates. -/
theorem pairSourceSpaceSubbasis (h : Listed Γ q d A)
    (r : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (r i).1.1.val)) (h2 : Num Γ (fun i => (r i).1.2.val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Subbasis Γ (fun i => ((q i).localBasis d (pairCenter (r i))).2)
      (fun i => pairSourceSpace (A i).rules (r i) (g i)) := by
  have l1 := h.atRow (fun i => (r i).1.1) h1
  have l2 := h.atRow (fun i => (r i).1.2) h2
  have corner := h.known.toView.localCorner d (fun i => pairCenter (r i)) l1.center
  have hU1 := h.source (fun i => (r i).1.1) h1 g hg
  have hU2 := castWord (fun i c => (q i).localBasis d c) (fun i => (r i).2.symm)
    (h.source (fun i => (r i).1.2) h2 g hg)
  have hK2 := castSubbasis (fun i c => (q i).localBasis d c) (fun i => (r i).2.symm) l2.kernel
  exact interSubbasis ⟨corner.algebra.prime, corner.algebra.size⟩
    (translatedSubbasis corner.algebra l1.kernel _ hU1)
    (translatedSubbasis corner.algebra hK2 _ hU2)

/-- Subbasis of `pairTargetSpace` in the common corner coordinates. -/
theorem pairTargetSpaceSubbasis (h : Listed Γ q d A)
    (r : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (r i).1.1.val)) (h2 : Num Γ (fun i => (r i).1.2.val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Subbasis Γ (fun i => ((q i).localBasis d (pairCenter (r i))).2)
      (fun i => pairTargetSpace (A i).rules (r i) (g i)) := by
  have l1 := h.atRow (fun i => (r i).1.1) h1
  have l2 := h.atRow (fun i => (r i).1.2) h2
  have corner := h.known.toView.localCorner d (fun i => pairCenter (r i)) l1.center
  have hT1 := targetAnchorWord h (fun i => (r i).1.1) h1 g hg
  have hT2 := castWord (fun i c => (q i).localBasis d c) (fun i => (r i).2.symm)
    (targetAnchorWord h (fun i => (r i).1.2) h2 g hg)
  have hK2 := castSubbasis (fun i c => (q i).localBasis d c) (fun i => (r i).2.symm) l2.kernel
  exact interSubbasis ⟨corner.algebra.prime, corner.algebra.size⟩
    (translatedSubbasis corner.algebra l1.kernel _ hT1)
    (translatedSubbasis corner.algebra hK2 _ hT2)

/-- Execute `pairSourceFind` via `CommonRAM.run`. -/
theorem pairSourceCode (h : Listed Γ q d A)
    (r : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (r i).1.1.val)) (h2 : Num Γ (fun i => (r i).1.2.val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => unitCode ((q i).localBasis d (pairCenter (r i))).2
      (pairSourceFind (A i) ((q i).localBasis d) (r i) (g i))) := by
  have l1 := h.atRow (fun i => (r i).1.1) h1
  have corner := h.known.toView.localCorner d (fun i => pairCenter (r i)) l1.center
  exact CommonRAM.run corner.algebra (pairKSubbasis h r h1 h2)
    (pairSourceSpaceSubbasis h r h1 h2 g hg)

/-- Execute `pairTargetFind` via `CommonRAM.run`. -/
theorem pairTargetCode (h : Listed Γ q d A)
    (r : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (r i).1.1.val)) (h2 : Num Γ (fun i => (r i).1.2.val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => unitCode ((q i).localBasis d (pairCenter (r i))).2
      (pairTargetFind (A i) ((q i).localBasis d) (r i) (g i))) := by
  have l1 := h.atRow (fun i => (r i).1.1) h1
  have corner := h.known.toView.localCorner d (fun i => pairCenter (r i)) l1.center
  exact CommonRAM.run corner.algebra (pairKSubbasis h r h1 h2)
    (pairTargetSpaceSubbasis h r h1 h2 g hg)

/-- Observable bit for `(pairSource (A i).rules (r i) (g i)).Nonempty`. -/
theorem pairSourceBit (h : Listed Γ q d A)
    (r : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (r i).1.1.val)) (h2 : Num Γ (fun i => (r i).1.2.val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Num Γ (fun i => bit ((pairSource (A i).rules (r i) (g i)).Nonempty)) :=
  (present (pairSourceCode h r h1 h2 g hg)).congr fun i =>
    congrArg bit (propext (pairSourceFind_isSome (A i) ((q i).localBasis d) (r i) (g i)))

/-- Observable bit for `(pairTarget (A i).rules (r i) (g i)).Nonempty`. -/
theorem pairTargetBit (h : Listed Γ q d A)
    (r : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (r i).1.1.val)) (h2 : Num Γ (fun i => (r i).1.2.val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Num Γ (fun i => bit ((pairTarget (A i).rules (r i) (g i)).Nonempty)) :=
  (present (pairTargetCode h r h1 h2 g hg)).congr fun i =>
    congrArg bit (propext (pairTargetFind_isSome (A i) ((q i).localBasis d) (r i) (g i)))

/-- Observable bit for `PairPasses (A i) (q i).gens (s i)` at slot `s`. -/
theorem pairPassesBit (h : Listed Γ q d A)
    (s : ∀ i, Fin ((A i).n * (A i).n)) (hs : Num Γ (fun i => (s i).val)) :
    Num Γ (fun i => bit (PairPasses (A i) (q i).gens (s i))) := by
  obtain ⟨hd, hm⟩ := View.split (m := fun i => (A i).n) s h.action.count hs
  have hsame := sameCenterBit h (fun i => (s i).divNat) (fun i => (s i).modNat) hd hm
  apply cases_word (P := fun i => SameSlot (A i) (s i)) hsame
  · let e := @Subtype.val α (fun i => SameSlot (A i) (s i))
    have h' := h.reindex e
    let r : ∀ i : Subtype (fun i => SameSlot (A i) (s i)), SameCenter (A (e i)).c :=
      fun i => ⟨((s (e i)).divNat, (s (e i)).modNat), i.property⟩
    have h1 := hd.reindex e
    have h2 := hm.reindex e
    have hone : Scan.Table (Γ.reindex e) (fun i => (q (e i)).u 1) :=
      Word.congr (Scan.Table.identity h'.known.degree) fun i => by simp only [map_one]
    have htgt := pairTargetBit h' r h1 h2 (fun _ => 1) hone
    let m := fun i : Subtype (fun i => SameSlot (A i) (s i)) => (q (e i)).gens.length
    have hm_len := Atom.Probe.count (l := fun i => (q (e i)).gens)
      (f := fun i => (q (e i)).u) h'.known.labels
    have hg := Atom.Probe.entries (l := fun i => (q (e i)).gens)
      (f := fun i => (q (e i)).u) h'.known.labels h'.known.degree
    have hsrc := pairSourceBit (h'.liftFin m) (fun z => r z.1) (h1.liftFin m) (h2.liftFin m)
      (fun z => (q (e z.1)).gens.get z.2) hg
    have hallg := allFin (P := fun i k =>
        (pairSource (A (e i)).rules (r i) ((q (e i)).gens.get k)).Nonempty) hm_len hsrc
    refine (bit_and htgt hallg).congr fun i => ?_
    apply congrArg bit
    exact propext ⟨fun ⟨a, b⟩ _ => ⟨a, b⟩, fun h => h i.property⟩
  · refine (Num.const _ 1).congr fun i => ?_
    exact (bit_true fun hs => (i.property hs).elim).symm

/-- Observable bit for `AllPairsPass (A i) (q i).gens`. -/
theorem allPairsPassBit (h : Listed Γ q d A) :
    Num Γ (fun i => bit (AllPairsPass (A i) (q i).gens)) := by
  let nn := fun i => (A i).n * (A i).n
  have hnn : Num Γ nn := h.action.count.mul h.action.count
  exact allFin (P := fun i r => PairPasses (A i) (q i).gens r) hnn
    (pairPassesBit (h.liftFin nn) Sigma.snd (Num.finIndex Γ nn))

/-- Observable bit for `PairEqualK (A i) (s i)` at slot `s`. -/
theorem pairEqualKBit (h : Listed Γ q d A)
    (s : ∀ i, Fin ((A i).n * (A i).n)) (hs : Num Γ (fun i => (s i).val)) :
    Num Γ (fun i => bit (PairEqualK (A i) (s i))) := by
  obtain ⟨hd, hm⟩ := View.split (m := fun i => (A i).n) s h.action.count hs
  have hsame := sameCenterBit h (fun i => (s i).divNat) (fun i => (s i).modNat) hd hm
  apply cases_word (P := fun i => SameSlot (A i) (s i)) hsame
  · let e := @Subtype.val α (fun i => SameSlot (A i) (s i))
    have h' := h.reindex e
    have l1 := h'.atRow (fun i => (s (e i)).divNat) (hd.reindex e)
    have l2 := h'.atRow (fun i => (s (e i)).modNat) (hm.reindex e)
    have hK2 := castSubbasis (fun i c => (q (e i)).localBasis d c)
      (fun i => i.property.symm) l2.kernel
    refine (equalSubbasisBit l1.kernel hK2).congr fun i => ?_
    apply congrArg bit
    apply propext
    constructor
    · intro heq _
      exact Subalgebra.toSubmodule_injective heq
    · intro hK
      exact congrArg Subalgebra.toSubmodule (hK i.property)
  · refine (Num.const _ 1).congr fun i => ?_
    exact (bit_true fun hs => (i.property hs).elim).symm

/-- Locate the canonical failing slot `failingSlot` via `firstFin`. -/
theorem failingSlotNum (h : Listed Γ q d A)
    (hf : ∀ i, ¬ AllPairsPass (A i) (q i).gens) :
    Num Γ (fun i => (failingSlot (A i) (q i).gens (hf i)).val) := by
  let nn := fun i => (A i).n * (A i).n
  have hnn : Num Γ nn := h.action.count.mul h.action.count
  exact firstFin (p := fun i r => ¬ PairPasses (A i) (q i).gens r) hnn
    (bit_not (pairPassesBit (h.liftFin nn) Sigma.snd (Num.finIndex Γ nn)))
    (fun i => failingSlot (A i) (q i).gens (hf i))
    (fun i => failingSlot_spec (A i) (q i).gens (hf i))
    (fun i j hj => not_not.mpr (failingSlot_before (A i) (q i).gens (hf i) j hj))

/-- Locate the canonical unequal-kernel slot `unequalSlot` via `firstFin`. -/
theorem unequalSlotNum (h : Listed Γ q d A)
    (hall : ∀ i, AllPairsPass (A i) (q i).gens)
    (hfail : ∀ i, ¬ Common.Successful (A i).rules (q i).gens) :
    Num Γ (fun i => (unequalSlot (A i) (q i).gens (hall i) (hfail i)).val) := by
  let nn := fun i => (A i).n * (A i).n
  have hnn : Num Γ nn := h.action.count.mul h.action.count
  exact firstFin (p := fun i r => ¬ PairEqualK (A i) r) hnn
    (bit_not (pairEqualKBit (h.liftFin nn) Sigma.snd (Num.finIndex Γ nn)))
    (fun i => unequalSlot (A i) (q i).gens (hall i) (hfail i))
    (fun i => unequalSlot_spec (A i) (q i).gens (hall i) (hfail i))
    (fun i j hj => not_not.mpr (unequalSlot_before (A i) (q i).gens (hall i) (hfail i) j hj))

end ListedPairs

end GI.RAM.Auxiliary.SingleExponential.Components.Subfields
