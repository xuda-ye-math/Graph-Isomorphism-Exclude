module

public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Orbit
public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Pairs
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Movement
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Cells

@[expose] public section

/-!
# Pair-stabilizer cover and orbit demand in RAM

Compute the two-step Schreier stabilizer list of a same-center ordered pair
without requiring transitivity on the intermediate subgroup, display the
resulting coset deck, and replay the unequal-kernel orbit demand `deckDemand`
as a `Listed` family.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

section StabilizerWord

variable {α : Type} {Γ : Context α} {s n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {π : ∀ i, G i →* Perm (s i)} {ρ : ∀ i, RightAction (G i) (Fin (n i))}

private theorem selfFound {G : Type} [Group G] {n : ℕ}
    (ρ : RightAction G (Fin n)) (x : Fin n) (l : List G) :
    ((Sift.orbitReps ρ x l).find? fun g => decide (ρ.act x g = x)).isSome := by
  cases h : (Sift.orbitReps ρ x l).find? fun g => decide (ρ.act x g = x) with
  | some => rfl
  | none =>
    obtain ⟨r, hr, he⟩ := Sift.orbitReps_complete ρ x l (Subgroup.one_mem _)
    rw [ρ.act_one] at he
    exact False.elim (List.find?_eq_none.mp h r hr (decide_eq_true he))

/-- Compute the Schreier stabilizer generator list of a point `x` from any generator list `l`
in RAM, without requiring transitivity. -/
theorem stabilizerListWord (a : CoverRAM.Action Γ π ρ) (hs : Num Γ s)
    (l : ∀ i, List (G i)) (labels : PermList Γ (fun i => (l i).map (π i)))
    (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    PermList Γ (fun i => (Sift.stabilizerList (ρ i) (x i) (l i)).map (π i)) := by
  let rep : ∀ i, G i := fun i =>
    ((Sift.orbitReps (ρ i) (x i) (l i)).find? fun g => decide ((ρ i).act (x i) g = x i)).get
      (selfFound (ρ i) (x i) (l i))
  have haligned : Word Γ (fun i => Solvable.reply (π i) (some
      ⟨Sift.stabilizerList (ρ i) (x i) (l i), rep i⟩)) := by
    have hn := a.count
    have act := a.list hs l labels
    let ps := fun i => (l i).map ((π i).prod (ρ i).toPerm)
    have hp : Scan.Batch Γ ps := Direct.Extension.paired l (fun i => π i) (fun i => (ρ i).toPerm)
      hs hn labels act
    have header : Word Γ (fun i => Request.header (ps i)) :=
      hs.put.append (hn.put.append hp)
    have req : Word Γ (fun i => Align.request (ps i) (x i) (x i)) :=
      header.append ((hx.add (Num.const _ 1)).put.append (hx.add (Num.const _ 1)).put)
    apply (Align.transport_word (ps := ps) (i := x) (j := x) req).congr
    intro i
    have he : Align.onList (l i) (ρ i) (x i) (x i) = some
        ⟨Sift.stabilizerList (ρ i) (x i) (l i), rep i⟩ := by
      unfold Align.onList
      rw [(Option.some_get (selfFound (ρ i) (x i) (l i))).symm]
      rfl
    unfold Align.reply
    have w := Align.onList_project (l i) (ρ i) (x i) (x i) (π i)
    rw [he] at w
    exact congrArg (Payload.cosetCodec _).option.put w
  exact (Solvable.parts π
    (fun i => some ⟨Sift.stabilizerList (ρ i) (x i) (l i), rep i⟩) hs haligned).1

end StabilizerWord

section PairOrbit

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

/-- Compressed stabilizer generators of the first leaf of `p₀`. -/
theorem stabFirstWord (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) :
    PermList Γ (fun i => (stabFirst (A i) (q i).gens (p₀ i)).map (q i).u) := by
  have hraw := stabilizerListWord h.action h.known.degree
    (fun i => (q i).gens) h.known.labels (fun i => (p₀ i).1.1) h1
  exact Word.congr (hraw.compressed h.known.degree) fun i =>
    congrArg (Codec.permutation _).list.put
      (Window.compress_map (q i).u (q i).faithful groupMember_spec groupMember_spec _)

/-- Compressed stabilizer generators of the ordered pair `p₀`. -/
theorem stabListWord (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val)) :
    PermList Γ (fun i => (stabList (A i) (q i).gens (p₀ i)).map (q i).u) := by
  have hraw := stabilizerListWord h.action h.known.degree
    (fun i => stabFirst (A i) (q i).gens (p₀ i)) (stabFirstWord h p₀ h1)
    (fun i => (p₀ i).1.2) h2
  exact Word.congr (hraw.compressed h.known.degree) fun i =>
    congrArg (Codec.permutation _).list.put
      (Window.compress_map (q i).u (q i).faithful groupMember_spec groupMember_spec _)

variable [∀ i, Finite (G i)]

/-- Displayed coset cover `pairDeck` for the orbit of `p₀`. -/
theorem pairDeckDisplay (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val)) :
    CoverRAM.Display Γ (fun i => (q i).u)
      (fun i => pairDeck (A i) (q i).gens (p₀ i) (q i).top) :=
  CoverRAM.build (fun i => (q i).u) (fun i => (q i).faithful)
    (fun i => (q i).gens) (fun i => (q i).top)
    (fun i => pairStab (A i).rules (p₀ i))
    (fun i => stabList (A i) (q i).gens (p₀ i))
    (fun i => stabList_eq (A i) (q i).gens (p₀ i) (q i).top)
    (fun i => pairStab_index_le_sq (A i) (p₀ i))
    h.known.degree
    ((h.action.count.mul h.action.count).congr fun i => (sq (A i).n).symm)
    h.known.labels
    (stabListWord h p₀ h1 h2)

/-- Observable leaf coordinates of `pairAt` at any displayed row `j` of `pairDeck`. -/
theorem pairAtCoords (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val))
    (j : ∀ i, (pairDeck (A i) (q i).gens (p₀ i) (q i).top).Index)
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (pairAt (A i) (q i).gens (p₀ i) (q i).top (j i)).1.1.val) ∧
      Num Γ (fun i => (pairAt (A i) (q i).gens (p₀ i) (q i).top (j i)).1.2.val) := by
  have disp := pairDeckDisplay h p₀ h1 h2
  have rep := disp.rep j hj
  exact ⟨h.action.act (fun i => (p₀ i).1.1) h1 _ rep,
    h.action.act (fun i => (p₀ i).1.2) h2 _ rep⟩

/-- Physical replay of `deckDemand` when every pair test passes and `p₀` has unequal leaf kernels. -/
theorem listedDeckDemand [∀ i, IsSemisimpleRing ((q i).side d).coeff]
    (h : Listed Γ q d A)
    (hspan : ∀ i z, centerClosure ((A i).rules.K z) = ⊤)
    (hall : ∀ i, AllPairsPass (A i) (q i).gens)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val))
    (hne : ∀ i, (A i).rules.K (p₀ i).1.1 ≠ castSubalgebra (p₀ i).2.symm ((A i).rules.K (p₀ i).1.2)) :
    Listed Γ q d (fun i => deckDemand (A i) ((q i).localBasis d) (q i).gens (q i).top
      (hspan i) (hall i) (p₀ i) (hne i)) where
  known := h.known
  action := (pairDeckDisplay h p₀ h1 h2).shown
  leaf {_β _Δ e} inc j hj := by
    have h' := h.weaken inc
    have h1' := h1.weaken inc
    have h2' := h2.weaken inc
    obtain ⟨c1, c2⟩ := pairAtCoords h' (fun i => p₀ (e i)) h1' h2' j hj
    have l1 := h'.atRow (fun i => (pairAt (A (e i)) (q (e i)).gens (p₀ (e i)) (q (e i)).top (j i)).1.1) c1
    have corner := h'.known.toView.localCorner d
      (fun i => pairCenter (pairAt (A (e i)) (q (e i)).gens (p₀ (e i)) (q (e i)).top (j i))) l1.center
    have hone : Scan.Table _ (fun i => (q (e i)).u 1) :=
      Word.congr (Scan.Table.identity h'.known.degree) fun i => by simp only [map_one]
    have hV := BasisRAM.value
      (pairTargetCode h' (fun i => pairAt (A (e i)) (q (e i)).gens (p₀ (e i)) (q (e i)).top (j i))
        c1 c2 (fun _ => 1) hone)
      (fun i => deckV (A (e i)) ((q (e i)).localBasis d) (q (e i)).gens (q (e i)).top
        (p₀ (e i)) (hall (e i)) (j i))
      (fun i => (Option.some_get _).symm)
    exact ⟨l1.center,
      centerClosureSubbasis corner.algebra
        (pairKSubbasis h' (fun i => pairAt (A (e i)) (q (e i)).gens (p₀ (e i)) (q (e i)).top (j i)) c1 c2),
      hV⟩
  label {_β _Δ e} inc j hj g hg := by
    have h' := h.weaken inc
    have h1' := h1.weaken inc
    have h2' := h2.weaken inc
    obtain ⟨c1, c2⟩ := pairAtCoords h' (fun i => p₀ (e i)) h1' h2' j hj
    exact BasisRAM.value
      (pairSourceCode h' (fun i => pairAt (A (e i)) (q (e i)).gens (p₀ (e i)) (q (e i)).top (j i))
        c1 c2 g hg)
      (fun i => deckU (A (e i)) ((q (e i)).localBasis d) (q (e i)).gens (q (e i)).top
        (p₀ (e i)) (hall (e i)) (j i) (g i))
      (fun i => (Option.some_get _).symm)

end PairOrbit

end GI.RAM.Auxiliary.SingleExponential.Components.Subfields
