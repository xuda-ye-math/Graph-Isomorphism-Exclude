module

public import GIReduce.Auxiliary.Common.Restore
public import GITheory.Auxiliary.Common.Forced

@[expose] public section

/-!
# Computing the right stabilizer and a translating unit

The only input lists for the subspaces are spanning rows in the
initial common algebra. The current algebra is also given by rows.
A unit in the current algebra is recovered by the two-copy test.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M]

namespace Window

variable [DecidableEq F] {t : ℕ} {C : Subalgebra F M} (d : Basis (Fin t) F M)
  (r : Rows C t) (ls ns : List M)

def fixed : Rows (preserving M (rowSpan F ls)) t where
  list := preservingRows d d ls
  span := preservingRows_span d d ls rfl
  short := (preservingRows_length d d ls).le

def subalgebra : Rows (stabilizer C (rowSpan F ls)) t := r.meet (fixed d ls) d

def action (C : Subalgebra F M) : Cᵐᵒᵖ →ₐ[F] End F M :=
  (Context.coeffAction F M M).comp (AlgHom.op C.val)

def basis : IndexedBasis F C := explicitBasis d C.toSubmodule r.list r.span

variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)

def search := TwoCopies.unitTest ((basis d r).2.map (opLinearEquiv F)) (action C)
  (Coordinates.fromBasis d) ls ns e

def choose : Option Cˣ :=
  (search d r ls ns e).pmap (p := IsUnit) (fun z h => withInverse (basis d r).2 z.unop h.unop)
    (fun _ hz => (TwoCopies.unitTest_some _ _ _ _ _ _ hz).1)

def embed (u : Cˣ) : Mˣ := Units.map C.val.toMonoidHom u

theorem chosen {u : Cˣ} (h : choose d r ls ns e = some u) :
    move (rowSpan F ls) (embed u) = rowSpan F ns := by
  obtain ⟨z,hz,he,rfl⟩ := Option.pmap_eq_some_iff.mp h
  exact (TwoCopies.unitTest_some _ _ _ _ _ _ he).2

theorem choose_iff [Finite M] : (choose d r ls ns e).isSome ↔
    ∃ u : Mˣ, u.val ∈ C ∧ move (rowSpan F ls) u = rowSpan F ns := by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hh
    exact ⟨embed u,u.val.property,chosen _ _ _ _ _ hu⟩
  · rintro ⟨u,hu,h⟩
    rw [choose,Option.isSome_pmap,search,TwoCopies.unitTest_iff]
    exact ⟨turn (restrictUnit C u hu),h⟩

end Window

end GI.Auxiliary.Common
