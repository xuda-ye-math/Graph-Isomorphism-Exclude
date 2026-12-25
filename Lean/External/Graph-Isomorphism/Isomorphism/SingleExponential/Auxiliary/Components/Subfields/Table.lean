module

public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Table
public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Orbit
public import Isomorphism.SingleExponential.Auxiliary.Operators.Assembly
public import GIMachine.Auxiliary.SingleExponential.Components.Service
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Pair comparison table and small-table solver call in RAM

Compute the first and second derived generator lists of the pair stabilizer
via iterated normal-closure commutators, enumerate the bounded transversal of
size at most `2 ^ (4 * s)`, evaluate each table cell on `pairDeck` by testing
shifted representatives and merging surviving cosets, and feed the resulting
`SmallTable.Problem` to a `SmallTable.Solver` to produce a `Nonfull q.goal`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate

section ProblemDef

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G] [Finite G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {d : Hand} (q : Comparison p G X W) [IsSemisimpleRing (q.side d).coeff]
    (A : Demand q.P q.R q.x.val q.y.val d) (p₀ : SameCenter A.c)
    (hspan : ∀ z, centerClosure (A.rules.K z) = ⊤)

/-- Package the orbit pair comparison table as a `SmallTable.Problem`. -/
def pairTableProblem : SmallTable.Problem where
  G := G
  s := Fintype.card X
  u := q.u
  faithful := q.faithful
  gens := q.gens
  top := q.top
  t := pairTableInput A q.gens q.top p₀ q.u q.faithful hspan
  bound := pairCell_short A q.gens q.top p₀ q.u q.faithful

/-- Non-full restriction on `q.goal` returned by `SmallTable.Solver` on a failing pair `p₀`. -/
def pairTableCut (S : SmallTable.Solver)
    (hfail : ¬ (pairTarget A.rules p₀ 1).Nonempty ∨
      ∃ g ∈ q.gens, ¬ (pairSource A.rules p₀ g).Nonempty) :
    Nonfull q.goal where
  answer := S.run (pairTableProblem q A p₀ hspan)
  contains := (solutions_subset_pairTableInput A q.gens q.top p₀ q.u q.faithful hspan).trans
    (S.good (pairTableProblem q A p₀ hspan)).1.symm.subset
  proper := fun e =>
    pairTableInput_ne_univ_of_fails A q.gens q.top p₀ q.u q.faithful hspan hfail
      ((S.good (pairTableProblem q A p₀ hspan)).1.symm.trans e)

end ProblemDef

section PhysicalTable

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

/-- Displayed stabilizer generators of `p₀` as elements of `pairStab`. -/
theorem stabGensWord (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val)) :
    PermList Γ (fun i => (stabGens (A i) (q i).gens (q i).top (p₀ i)).map
      ((q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)) := by
  apply Word.congr (stabListWord h p₀ h1 h2)
  intro i
  dsimp only
  rw [← stabGens_map (A i) (q i).gens (q i).top (p₀ i), List.map_map]
  rfl

variable [∀ i, DecidableEq (G i)]

/-- Displayed generator list of the first derived subgroup `H'` inside `pairStab`. -/
theorem firstGensWord (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val)) :
    PermList Γ (fun i => (firstGens (A i) (q i).gens (q i).top (p₀ i) (q i).u).map
      ((q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)) := by
  have hS := stabGensWord h p₀ h1 h2
  apply Word.congr (Atom.Grow.bracket_word hS hS h.known.degree)
  intro i
  apply congrArg (Codec.permutation _).list.put
  symm
  dsimp only [firstGens, NormalList.bracket]
  have hmap := Image.normal_map (stabAction (A i) (p₀ i) (q i).u)
    (stabAction_faithful (A i) (p₀ i) (q i).u (q i).faithful)
    (List.finRange _) List.mem_finRange
    ((q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)
    ((q i).faithful.comp Subtype.val_injective) (Fintype.card_fin _)
    (stabGens (A i) (q i).gens (q i).top (p₀ i))
    (NormalList.commutators (stabGens (A i) (q i).gens (q i).top (p₀ i))
      (stabGens (A i) (q i).gens (q i).top (p₀ i)))
  rw [hmap, Atom.Grow.commutators_map, Atom.Grow.bracket]

/-- Displayed generator list of the second derived subgroup `H''` inside `pairStab`. -/
theorem secondGensHWord (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val)) :
    PermList Γ (fun i => (secondGensH (A i) (q i).gens (q i).top (p₀ i) (q i).u).map
      ((q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)) := by
  have hS := stabGensWord h p₀ h1 h2
  have hF := firstGensWord h p₀ h1 h2
  apply Word.congr (Atom.Grow.bracket_word hS hF h.known.degree)
  intro i
  apply congrArg (Codec.permutation _).list.put
  symm
  dsimp only [secondGensH, NormalList.bracket]
  have hmap := Image.normal_map (stabAction (A i) (p₀ i) (q i).u)
    (stabAction_faithful (A i) (p₀ i) (q i).u (q i).faithful)
    (List.finRange _) List.mem_finRange
    ((q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)
    ((q i).faithful.comp Subtype.val_injective) (Fintype.card_fin _)
    (stabGens (A i) (q i).gens (q i).top (p₀ i))
    (NormalList.commutators (firstGens (A i) (q i).gens (q i).top (p₀ i) (q i).u)
      (firstGens (A i) (q i).gens (q i).top (p₀ i) (q i).u))
  rw [hmap, Atom.Grow.commutators_map, Atom.Grow.bracket]

/-- Displayed generator list of `H''` embedded in the ambient group `G`. -/
theorem secondGensWord (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val)) :
    PermList Γ (fun i => (secondGens (A i) (q i).gens (q i).top (p₀ i) (q i).u).map (q i).u) := by
  apply Word.congr (secondGensHWord h p₀ h1 h2)
  intro i
  dsimp only [secondGens]
  rw [List.map_map]
  rfl

variable [∀ i, Finite (G i)]

/-- Displayed transversal `secondReps` of `H''` in `H` of size at most `2 ^ (4 * s)`. -/
theorem secondRepsWord (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val)) :
    PermList Γ (fun i =>
      (secondReps (A i) (q i).gens (q i).top (p₀ i) (Fintype.card (X i))).map
        ((q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)) := by
  classical
  have hcap : Num Γ (fun i => 2 ^ (4 * Fintype.card (X i))) :=
    (Locate.power hb 4).congr fun i => by rw [← pow_mul, Nat.mul_comm (Fintype.card (X i)) 4]
  have hmatch : Seed.Matches Γ
      (fun i => cosets (secondDerived (A i).rules (p₀ i)))
      (fun _ => QuotientGroup.mk 1)
      (fun i => (q i).u.comp (pairStab (A i).rules (p₀ i)).subtype) :=
    AnchorRAM.Moving.cosetMatches
      (π := fun i => (q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)
      (fun i => (q i).faithful.comp Subtype.val_injective)
      (fun i => secondDerived (A i).rules (p₀ i))
      (fun i => secondGensH (A i) (q i).gens (q i).top (p₀ i) (q i).u)
      (fun i => secondGensH_eq (A i) (q i).gens (q i).top (p₀ i) (q i).u (q i).faithful)
      h.known.degree (secondGensHWord h p₀ h1 h2)
  have hbound : ∀ i,
      (secondReps (A i) (q i).gens (q i).top (p₀ i) (Fintype.card (X i))).length ≤
        2 ^ (4 * Fintype.card (X i)) := fun i =>
    (bounded_iff (secondDerived (A i).rules (p₀ i))
      (stabGens (A i) (q i).gens (q i).top (p₀ i))
      (stabGens_top (A i) (q i).gens (q i).top (p₀ i))
      (2 ^ (4 * Fintype.card (X i)))).mpr
      (secondDerived_index_fin (A i) (p₀ i) (q i).u (q i).faithful)
  exact Seed.stages
    (fun i => cosets (secondDerived (A i).rules (p₀ i)))
    (fun _ => QuotientGroup.mk 1)
    (fun i => (q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)
    (fun i => stabGens (A i) (q i).gens (q i).top (p₀ i))
    h.known.degree hcap (stabGensWord h p₀ h1 h2) hbound hmatch

/-- Displayed conjugated `H''` generator list at row `j` of `pairDeck`. -/
theorem atRowH2Word (h : Listed Γ q d A)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val))
    (j : ∀ i, (pairDeck (A i) (q i).gens (p₀ i) (q i).top).Index)
    (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i =>
      (atRowH2 (A i) (q i).gens (q i).top (p₀ i) (q i).u (j i)).map (q i).u) := by
  let l := fun i => secondGens (A i) (q i).gens (q i).top (p₀ i) (q i).u
  let n := fun i => (l i).length
  let f := fun i => (q i).u ∘
    (MulAut.conj ((pairDeck (A i) (q i).gens (p₀ i) (q i).top).rep (j i))⁻¹).toMonoidHom
  have hl := secondGensWord h p₀ h1 h2
  have len := Atom.Probe.count (l := l) (f := fun i => (q i).u) hl
  have p := Atom.Probe.entries (l := l) (f := fun i => (q i).u) hl h.known.degree
  have disp := pairDeckDisplay h p₀ h1 h2
  have v := disp.rep j hj
  have r := h.known.degree.liftFin n
  have a := (((v.inv h.known.degree).liftFin n).mul p r).mul (v.liftFin n) r
  have hf : Scan.Table (Γ.bindFin n) (fun z => f z.1 ((l z.1).get z.2)) := by
    apply Word.congr a
    intro z
    simp only [f, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_inv_apply,
      map_mul, map_inv]
  apply Word.congr (Atom.Probe.mapTables (l := l) f len hf)
  intro i
  dsimp only
  rw [atRowH2, List.map_map]

/-- Displayed candidate transporter `cellCand` at `(j, k, m)`. -/
theorem cellCandTable (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val))
    (j k : ∀ i, (pairDeck (A i) (q i).gens (p₀ i) (q i).top).Index)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val))
    (m : ∀ i, Fin (secondReps (A i) (q i).gens (q i).top (p₀ i) (Fintype.card (X i))).length)
    (hm : Num Γ (fun i => (m i).val)) :
    Scan.Table Γ (fun i =>
      (q i).u (cellCand (A i) (q i).gens (q i).top (p₀ i) (j i) (k i) (m i))) := by
  have disp := pairDeckDisplay h p₀ h1 h2
  have r1 := disp.rep j hj
  have r2 := disp.rep k hk
  have hrep : Scan.Table Γ (fun i =>
      (q i).u (((secondReps (A i) (q i).gens (q i).top (p₀ i)
        (Fintype.card (X i))).get (m i)).val)) :=
    Atom.Probe.get
      (l := fun i => secondReps (A i) (q i).gens (q i).top (p₀ i) (Fintype.card (X i)))
      (f := fun i => (q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)
      (secondRepsWord h hb p₀ h1 h2) h.known.degree (i := m) hm
  exact Word.congr (((r1.inv h.known.degree).mul hrep h.known.degree).mul r2 h.known.degree)
    fun i => by simp only [cellCand, map_mul, map_inv]

private theorem cellCand_act {p s : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Finite G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) (l : List G) (hl : listGroup l = ⊤) (p₀ : SameCenter A.c)
    (j k : (pairDeck A l p₀ hl).Index) (m : Fin (secondReps A l hl p₀ s).length) :
    (pairAction A.rules).act (pairAt A l p₀ hl j) (cellCand A l hl p₀ j k m) =
      pairAt A l p₀ hl k := by
  dsimp only [pairAt, cellCand]
  rw [← (pairAction A.rules).act_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
    (pairAction A.rules).act_mul]
  have hfix : (pairAction A.rules).act p₀ ((secondReps A l hl p₀ s).get m).val = p₀ :=
    ((secondReps A l hl p₀ s).get m).property
  rw [hfix]

/-- Displayed branch answer `cellBranch` at `(j, k, m)`. -/
theorem cellBranchWord (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val))
    (j k : ∀ i, (pairDeck (A i) (q i).gens (p₀ i) (q i).top).Index)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val))
    (m : ∀ i, Fin (secondReps (A i) (q i).gens (q i).top (p₀ i) (Fintype.card (X i))).length)
    (hm : Num Γ (fun i => (m i).val)) :
    Word Γ (fun i => Solvable.reply (q i).u
      (cellBranch (A i) (q i).gens (q i).top (p₀ i) (q i).u (j i) (k i) (m i))) := by
  have hat := atRowH2Word h p₀ h1 h2 j hj
  have hcand := cellCandTable h hb p₀ h1 h2 j k hj hk m hm
  obtain ⟨c1, c2⟩ := pairAtCoords h p₀ h1 h2 j hj
  have htgt := pairTargetBit h
    (fun i => pairAt (A i) (q i).gens (p₀ i) (q i).top (j i)) c1 c2
    (fun i => cellCand (A i) (q i).gens (q i).top (p₀ i) (j i) (k i) (m i)) hcand
  have hmem : Num Γ (fun i => bit
      (cellCand (A i) (q i).gens (q i).top (p₀ i) (j i) (k i) (m i) ∈
        pairTable (A i).rules
          (pairAt (A i) (q i).gens (p₀ i) (q i).top (j i))
          (pairAt (A i) (q i).gens (p₀ i) (q i).top (k i)))) := by
    refine htgt.congr fun i => congrArg bit (propext ?_)
    constructor
    · intro hne
      exact ⟨cellCand_act (A i) (q i).gens (q i).top (p₀ i) (j i) (k i) (m i), hne⟩
    · intro hm
      exact hm.2
  exact AnchorRAM.Moving.constant
    (fun i => (q i).u)
    (fun i => atRowH2 (A i) (q i).gens (q i).top (p₀ i) (q i).u (j i))
    (fun i => cellCand (A i) (q i).gens (q i).top (p₀ i) (j i) (k i) (m i))
    hat hcand
    (fun i => pairTable (A i).rules
      (pairAt (A i) (q i).gens (p₀ i) (q i).top (j i))
      (pairAt (A i) (q i).gens (p₀ i) (q i).top (k i)))
    hmem

/-- Displayed answer for cell `(j, k)` of the orbit pair comparison table. -/
theorem pairCellWord (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val))
    (j k : ∀ i, (pairDeck (A i) (q i).gens (p₀ i) (q i).top).Index)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Solvable.reply (q i).u
      (pairCell (A i) (q i).gens (q i).top (p₀ i) (q i).u (j i) (k i))) := by
  let len := fun i =>
    (secondReps (A i) (q i).gens (q i).top (p₀ i) (Fintype.card (X i))).length
  have hlen : Num Γ len :=
    Atom.Probe.count
      (l := fun i => secondReps (A i) (q i).gens (q i).top (p₀ i) (Fintype.card (X i)))
      (f := fun i => (q i).u.comp (pairStab (A i).rules (p₀ i)).subtype)
      (secondRepsWord h hb p₀ h1 h2)
  have hbranch := cellBranchWord (h.liftFin len) (hb.liftFin len)
    (fun z => p₀ z.1) (h1.liftFin len) (h2.liftFin len)
    (fun z => j z.1) (fun z => k z.1) (hj.liftFin len) (hk.liftFin len)
    Sigma.snd (Num.finIndex Γ len)
  exact AnchorRAM.Moving.merge
    (fun i => (q i).u) (fun i => (q i).faithful)
    (fun _ => groupMember) (fun _ => groupMember_spec)
    (fun i => cellBranch (A i) (q i).gens (q i).top (p₀ i) (q i).u (j i) (k i))
    h.known.degree hlen hbranch

/-- Visibility of `pairTableProblem` for the `SmallTable.Solver` interface. -/
theorem pairTableVisible [∀ i, IsSemisimpleRing ((q i).side d).coeff]
    (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hspan : ∀ i z, centerClosure ((A i).rules.K z) = ⊤)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val)) :
    SmallTable.Visible Γ (fun i => pairTableProblem (q i) (A i) (p₀ i) (hspan i)) where
  degree := h.known.degree
  budget := hb
  rows := (pairDeckDisplay h p₀ h1 h2).size
  labels := h.known.labels
  action := (pairDeckDisplay h p₀ h1 h2).actionList (fun i => (q i).gens) h.known.labels
  cells {_β _Δ f} inc j k hj hk :=
    pairCellWord (h.weaken inc) (hb.weaken inc) (fun i => p₀ (f i))
      (h1.weaken inc) (h2.weaken inc) j k hj hk

/-- Physical reply of `pairTableCut` via `SmallTable.Solver`. -/
theorem pairTableCutWord [∀ i, IsSemisimpleRing ((q i).side d).coeff]
    (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hspan : ∀ i z, centerClosure ((A i).rules.K z) = ⊤)
    (p₀ : ∀ i, SameCenter (A i).c)
    (h1 : Num Γ (fun i => (p₀ i).1.1.val)) (h2 : Num Γ (fun i => (p₀ i).1.2.val))
    (S : SmallTable.Solver)
    (hfail : ∀ i, ¬ (pairTarget (A i).rules (p₀ i) 1).Nonempty ∨
      ∃ g ∈ (q i).gens, ¬ (pairSource (A i).rules (p₀ i) g).Nonempty) :
    Word Γ (fun i => Solvable.reply (q i).u
      (pairTableCut (q i) (A i) (p₀ i) (hspan i) S (hfail i)).answer) :=
  S.physical (pairTableVisible h hb hspan p₀ h1 h2)

end PhysicalTable

end GI.RAM.Auxiliary.SingleExponential.Components.Subfields
