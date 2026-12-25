module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Decision
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Radical
public import GIMachine.Quartic.Affine.Operators.Structure
public import GIMachine.Quartic.Affine.Radical.Result

@[expose] public section

/-!
# The radical stage of affine cut selection

The probe is the first nonzero row of the Jacobson radical. A hit
produces the selected cut. A miss proves that the operator algebra
is semisimple and permits the commutant calculation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open GI.Faithful GI.FiniteAlgebra GI.Vector.Affine GI.RAM.Quartic Formula

section Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d) (hn : 0 < M.dimension)

def probe := GI.FiniteAlgebra.Nonunit.witness M.opData
  (GI.FiniteAlgebra.Radical.radicalRows M.opBasis)

theorem probe_none (he : probe M = none) : Ring.jacobson M.action.operators = ⊥ := by
  have hm := GI.FiniteAlgebra.Nonunit.witness_none M.opData he
  rw [GI.FiniteAlgebra.Radical.radicalRows_span] at hm
  apply bot_unique
  intro x hx
  have h : x ∈ (Ring.jacobson M.action.operators).restrictScalars (ZMod p) := hx
  rw [hm,Submodule.mem_bot] at h
  exact h

theorem probe_some {T : M.action.operators} (he : probe M = some T) :
    T ≠ 0 ∧ T ∈ Ring.jacobson M.action.operators := by
  obtain ⟨h,hz⟩ := GI.FiniteAlgebra.Nonunit.witness_some M.opData he
  have hm := row_mem (K := ZMod p) h
  rw [GI.FiniteAlgebra.Radical.radicalRows_span] at hm
  exact ⟨hz,hm⟩

theorem select_none (he : probe M = none) :
    M.select hn = M.fromSemisimple hn (probe_none M he) := by
  unfold probe at he
  rw [GI.Vector.Affine.Frame.select]
  split
  next T h => simp [he] at h
  next _ => rfl

theorem select_some {T : M.action.operators} (he : probe M = some T) :
    M.select hn = .inl (M.fromRadical T (probe_some M he).1 (probe_some M he).2) := by
  unfold probe at he
  rw [GI.Vector.Affine.Frame.select]
  split
  next U hu =>
    obtain rfl := Option.some.inj (hu.symm.trans he)
    let y : Decision M := .inl (M.fromRadical U (probe_some M he).1 (probe_some M he).2)
    have eval {P Q : Prop} (t : P ∧ Q) :
        And.casesOn (motive := fun _ => Decision M) t (fun _ _ => y) = y := by
      cases t
      rfl
    exact eval (GI.FiniteAlgebra.Nonunit.witness_some M.opData he)
  next h => simp [he] at h

def radicalTag := if (probe M).isSome then decision M (M.select hn) else [false]

end Module

namespace Data

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x)

include h

theorem probe_word : Word Γ (fun a => Elimination.result (M a).opData.tests (probe (M a))) :=
  h.radicalWitness (GI.RAM.Quartic.Affine.Radical.radicalRows
    (p := p) (n := fun a => (M a).opData.dimension) (A := fun a => (M a).action.operators)
    (fun a => (M a).opBasis) h.prime h.opDimension h.opTable)

theorem radical_tag (hn : ∀ a, 0 < (M a).dimension) :
    Word Γ (fun a => radicalTag (M a) (hn a)) := by
  apply GI.RAM.Quartic.Nonunit.by_result (p := p) (V := fun a => (M a).action.operators)
    (fun a => probe (M a)) h.probe_word
  · intro β e he
    apply (Word.bit _ false).congr
    intro b
    rw [radicalTag,he]
    rfl
  · intro β e T he ht
    have hz := fun b => probe_some (M (e b)) (he b)
    have hw := (h.reindex e).fromRadical T (fun b => (hz b).1) (fun b => (hz b).2) ht
    apply ((Word.bit _ true).append hw).congr
    intro b
    rw [radicalTag,he,select_some _ _ (he b)]
    rfl

end Data
end GI.RAM.First.Quartic.Inflation.Affine
