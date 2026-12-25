module

public import GIReduce.Vector.Affine.Factors.Generators
public import GIReduce.Vector.Affine.Factors.Conjugation

@[expose] public section

/-!
# Local coordinates without enumerating a quotient vector space

Use one linear fixed-vector equation per factor generator. The
normal form modulo their common fixed space gives separating tests
for the local quotient at the original coordinate width.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

variable [DecidableEq P] (i : w.Index)

def rows : List N.V := fixedRows N.action N.coords (w.factorGens i) []

theorem rows_length : (w.rows i).length = N.coords.gens.length := fixedRows_length _ _ _ _

theorem rows_span : rowSpan (ZMod p) (w.rows i) = w.system.window i := by
  ext v
  rw [rows,fixedRows_correct]
  have he : rowSpan (ZMod p) ([] : List N.V) = ⊥ := by simp [rowSpan]
  simp only [he,Submodule.mem_bot,sub_eq_zero]
  change _ ↔ w.lift i ≤ N.action.vectors.stabilizer v
  rw [← w.factorGens_eq i,listGroup,closure_le]
  rfl

def localCoords : Coordinates (ZMod p) (w.system.Component i) :=
  show Coordinates (ZMod p) (N.V ⧸ w.system.window i) from
    w.rows_span i ▸ N.coords.outside (w.rows i)

theorem local_lengths : (w.localCoords i).gens.length = N.coords.gens.length ∧
    (w.localCoords i).tests.length = N.coords.tests.length := by
  have h (U : Submodule (ZMod p) N.V) (he : rowSpan (ZMod p) (w.rows i) = U) :
      let a : Coordinates (ZMod p) (N.V ⧸ U) := he ▸ N.coords.outside (w.rows i)
      a.gens.length = N.coords.gens.length ∧ a.tests.length = N.coords.tests.length := by
    subst U
    exact ⟨(N.coords.cut_lengths _).2.1,(N.coords.cut_lengths _).2.2.2⟩
  exact h _ (w.rows_span i)

def componentEq : DecidableEq (w.system.Component i) := (w.localCoords i).decEq

end GI.Vector.Affine.Job.Seed
