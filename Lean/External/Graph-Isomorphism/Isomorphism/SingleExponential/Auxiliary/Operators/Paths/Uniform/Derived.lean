module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Uniform.Orbit
public import Isomorphism.SingleExponential.Auxiliary.Operators.Assembly
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Derived stabilizer generators and their bounded transversal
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

abbrev base : List a.stab :=
  opStabGens a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top

abbrev first : List a.stab :=
  opFirstGens a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top a.q.u

abbrev second : List a.stab :=
  opSecondGensH a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top a.q.u

abbrev ambient : List a.G :=
  opSecondGens a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top a.q.u

abbrev derived : Subgroup a.stab := opSecondDerived a.N a.n a.start

abbrev reps : List a.stab :=
  opSecondReps a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top a.s

open scoped Classical in
theorem short : a.reps.length ≤ 2 ^ (4 * a.s) :=
  (bounded_iff a.derived a.base
    (opStabGens_top a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top)
    (2 ^ (4 * a.s))).mpr
    (opSecondDerived_index_fin a.hf a.w a.start a.q.u a.q.faithful)

theorem faithful : Function.Injective a.label := a.q.faithful.comp Subtype.val_injective

theorem second_eq : listGroup a.second = a.derived :=
  opSecondGensH_eq a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top
    a.q.u a.q.faithful

end Task

theorem baseWord (h : Given Γ a) :
    PermList Γ (fun i => (a i).base.map (a i).label) := by
  apply Word.congr (generators h)
  intro i
  dsimp only [Task.gens]
  rw [← opStabGens_map (a i).q.aBasis.2 (a i).q.bBasis.2 (a i).hf (a i).w
    (a i).q.gens (a i).start (a i).q.top, List.map_map]
  rfl

/-- The two bracket computations use one numbering and the same ambient normal closure. -/
theorem bracketWord (h : Given Γ a) (l : ∀ i, List (a i).stab)
    (hl : PermList Γ (fun i => (l i).map (a i).label)) :
    PermList Γ (fun i => (NormalList.bracket
      (opStabAction (a i).hf (a i).w (a i).start (a i).q.u) (List.finRange (a i).s)
      (a i).base (l i) (l i)).map (a i).label) := by
  apply Word.congr (Atom.Grow.bracket_word (baseWord h) hl h.degree)
  intro i
  apply congrArg (Codec.permutation _).list.put
  symm
  dsimp only [NormalList.bracket]
  have hmap := Image.normal_map (opStabAction (a i).hf (a i).w (a i).start (a i).q.u)
    (opStabAction_faithful (a i).hf (a i).w (a i).start (a i).q.u (a i).q.faithful)
    (List.finRange _) List.mem_finRange (a i).label (a i).faithful (Fintype.card_fin _)
    (a i).base (NormalList.commutators (l i) (l i))
  refine hmap.trans ?_
  exact congrArg (Image.normal ((a i).base.map (a i).label))
    (Atom.Grow.commutators_map (a i).label (l i) (l i))

theorem secondWord (h : Given Γ a) :
    PermList Γ (fun i => (a i).second.map (a i).label) :=
  bracketWord h (fun i => (a i).first)
    (bracketWord h (fun i => (a i).base) (baseWord h))

theorem ambientWord (h : Given Γ a) :
    PermList Γ (fun i => (a i).ambient.map (a i).q.u) := by
  apply Word.congr (secondWord h)
  intro i
  dsimp only [Task.ambient, opSecondGens]
  rw [List.map_map]
  rfl

theorem repsWord (h : Given Γ a) (hb : Num Γ (fun i => 2 ^ (a i).s)) :
    PermList Γ (fun i => (a i).reps.map (a i).label) := by
  classical
  have hcap : Num Γ (fun i => 2 ^ (4 * (a i).s)) :=
    (Locate.power hb 4).congr fun i => by rw [← pow_mul, Nat.mul_comm (a i).s 4]
  have hmatch : Seed.Matches Γ (fun i => cosets (a i).derived)
      (fun _ => QuotientGroup.mk 1) (fun i => (a i).label) :=
    AnchorRAM.Moving.cosetMatches
      (π := fun i => (a i).label) (fun i => (a i).faithful)
      (fun i => (a i).derived) (fun i => (a i).second) (fun i => (a i).second_eq)
      h.degree (secondWord h)
  exact Seed.stages (fun i => cosets (a i).derived) (fun _ => QuotientGroup.mk 1)
    (fun i => (a i).label) (fun i => (a i).base)
    h.degree hcap (baseWord h) (fun i => (a i).short) hmatch

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM
