module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Uniform.Derived

@[expose] public section

/-!
# Cost tests on a coset of the second derived subgroup
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

open GI.Auxiliary.SingleExponential.Operators

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

namespace Task

variable (a : Task)

abbrev Row := a.deck.Index
abbrev Rep := Fin a.reps.length

abbrev kernel : a.Row → List a.G :=
  opAtRowH2 a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top a.q.u

abbrev candidate : a.Row → a.Row → a.Rep → a.G :=
  opCellCand a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top a.s

abbrev branch : a.Row → a.Row → a.Rep → Option (GeneratorCoset a.G) :=
  scalarCellBranch a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top a.q.u

abbrev cell : a.Row → a.Row → Tables.Answer a.G :=
  scalarCell a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top a.q.u

theorem candidate_act (j k : a.Row) (m : a.Rep) :
    (Network.Guide.optionAction a.N a.n).act (a.row j) (a.candidate j k m) = a.row k := by
  let ρ := Network.Guide.optionAction a.N a.n
  change ρ.act (ρ.act a.start (a.deck.rep j))
    ((a.deck.rep j)⁻¹ * (a.reps.get m).val * a.deck.rep k) = ρ.act a.start (a.deck.rep k)
  have hfix : ρ.act a.start (a.reps.get m).val = a.start := (a.reps.get m).property
  rw [← ρ.act_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, ρ.act_mul, hfix]

end Task

theorem kernelWord (h : Given Γ a) (j : ∀ i, (a i).Row) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((a i).kernel (j i)).map (a i).q.u) := by
  let l := fun i => (a i).ambient
  let n := fun i => (l i).length
  let f := fun i => (a i).q.u ∘
    (MulAut.conj ((a i).deck.rep (j i))⁻¹).toMonoidHom
  have hl := ambientWord h
  have len := Atom.Probe.count (l := l) (f := fun i => (a i).q.u) hl
  have p := Atom.Probe.entries (l := l) (f := fun i => (a i).q.u) hl h.degree
  have v := (display h).rep j hj
  have r := h.degree.liftFin n
  have conj := (((v.inv h.degree).liftFin n).mul p r).mul (v.liftFin n) r
  have hf : Scan.Table (Γ.bindFin n) (fun z => f z.1 ((l z.1).get z.2)) := by
    apply Word.congr conj
    intro z
    simp only [f, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_inv_apply,
      map_mul, map_inv]
  apply Word.congr (Atom.Probe.mapTables (l := l) f len hf)
  intro i
  dsimp only [Task.kernel, opAtRowH2]
  rw [List.map_map]

theorem candidateWord (h : Given Γ a) (hb : Num Γ (fun i => 2 ^ (a i).s))
    (j k : ∀ i, (a i).Row) (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val))
    (m : ∀ i, (a i).Rep) (hm : Num Γ (fun i => (m i).val)) :
    Scan.Table Γ (fun i => (a i).q.u ((a i).candidate (j i) (k i) (m i))) := by
  have d := display h
  have v := d.rep j hj
  have w := d.rep k hk
  have hrep : Scan.Table Γ (fun i => (a i).q.u (((a i).reps.get (m i)).val)) :=
    Atom.Probe.get (l := fun i => (a i).reps) (f := fun i => (a i).label)
      (repsWord h hb) h.degree (i := m) hm
  apply Word.congr (((v.inv h.degree).mul hrep h.degree).mul w h.degree)
  intro i
  change (Codec.permutation _).put _ = (Codec.permutation _).put
    ((a i).q.u (((a i).deck.rep (j i))⁻¹ * ((a i).reps.get (m i)).val * (a i).deck.rep (k i)))
  simp only [map_mul, map_inv]

theorem memBit (h : Given Γ a) (x y : ∀ i, (a i).Pair) (hx : Shown Γ x)
    (c : ∀ i, (a i).G) (hc : Scan.Table Γ (fun i => (a i).q.u (c i)))
    (hxy : ∀ i, (Network.Guide.optionAction (a i).N (a i).n).act (x i) (c i) = y i) :
    Num Γ (fun i => bit (c i ∈ scalarTable (a i).D (x i) (y i))) :=
  (costBit h x hx true c hc).congr fun i => congrArg bit
    (propext (Uniform.scalar_iff (a i).D (a i).coherent (a i).same (x i) (y i) (c i) (hxy i)).symm)

theorem branchWord (h : Given Γ a) (hb : Num Γ (fun i => 2 ^ (a i).s))
    (j k : ∀ i, (a i).Row) (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val))
    (m : ∀ i, (a i).Rep) (hm : Num Γ (fun i => (m i).val)) :
    Word Γ (fun i => Solvable.reply (a i).q.u ((a i).branch (j i) (k i) (m i))) := by
  let c := fun i => (a i).candidate (j i) (k i) (m i)
  let S := fun i => scalarTable (a i).D ((a i).row (j i)) ((a i).row (k i))
  have hc := candidateWord h hb j k hj hk m hm
  have htest : Num Γ (fun i => bit (c i ∈ S i)) :=
    memBit h (fun i => (a i).row (j i)) (fun i => (a i).row (k i))
      (rowShown h j hj) c hc (fun i => (a i).candidate_act (j i) (k i) (m i))
  exact AnchorRAM.Moving.constant (fun i => (a i).q.u) (fun i => (a i).kernel (j i))
    c (kernelWord h j hj) hc S htest

theorem cellWord (h : Given Γ a) (hb : Num Γ (fun i => 2 ^ (a i).s))
    (j k : ∀ i, (a i).Row) (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Solvable.reply (a i).q.u ((a i).cell (j i) (k i))) := by
  let n := fun i => (a i).reps.length
  have len : Num Γ n := Atom.Probe.count (l := fun i => (a i).reps)
    (f := fun i => (a i).label) (repsWord h hb)
  have ext : Given (Γ.bindFin n) (fun z => a z.1) :=
    h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have rows := branchWord ext (hb.liftFin n) (fun z => j z.1) (fun z => k z.1)
    (hj.liftFin n) (hk.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact AnchorRAM.Moving.merge (fun i => (a i).q.u) (fun i => (a i).q.faithful)
    (fun _ => groupMember) (fun _ => groupMember_spec)
    (fun i => (a i).branch (j i) (k i)) h.degree len rows

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM
