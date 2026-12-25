module

public import GITheory.Auxiliary.Residue.Flip
public import GIReduce.Auxiliary.Common.State

@[expose] public section

/-!
# Computing both lift functions on a full record

Use the reader at shift one. The only proof of totality needed at a
new argument comes from generation by the stored pairs.
-/

noncomputable section

namespace GI.Auxiliary.Common.Regular

open GI.Position.Batches Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Projection GI.Auxiliary.Residue

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M] {R : Regular F V M}
variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {n t : ℕ} {f : R.Endpoint A n t} {g : R.flip.Endpoint B n t} {T : Set (G × H)}
    [Finite M] {C : Subalgebra F M}

namespace Reader

variable (w : R.Reader A C 1) (l : ∀ i, ∃ b : Mˣ, R.Label A i b ∧ b.val ∈ C)

omit [Finite M] in
include l in
theorem total (i : G) : (w.get i).isSome := by
  rw [w.full,R.history_iff]
  obtain ⟨b,hb,hc⟩ := l i
  exact ⟨b,hb,by rwa [inv_one,mul_one]⟩

def select (i : G) : Cˣ :=
  let h := w.total l i
  restrictUnit C ((w.get i).get h) (by
    simpa only [inv_one,mul_one] using (w.correct i _ (Option.some_get h).symm).2)

def sections : Supports.Section (R := R) (A := A) C where
  choose := w.select l
  correct i := (w.correct i _ (Option.some_get (w.total l i)).symm).1

end Reader

variable [Finite (RowEnd F V)] [DecidableEq F]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def Endpoint.sections (f : R.Endpoint A n t) (r : Rows C t)
    (l : ∀ i, ∃ b : Mˣ, R.Label A i b ∧ b.val ∈ C) :
    Supports.Section (R := R) (A := A) C := by
  let := Module.Finite.of_basis f.cross.2
  let e := R.pullBasis f.cross.2 f.common f.vector r.list r.span
  exact (R.reader A C 1 f.support d f.vector f.coeff.2 e.2).sections l

namespace Record

variable (z : Record f g T C)

def source : Family F G C := (f.sections d z.rows z.first_full).family f.support

def targetSection : Supports.Section (R := R.flip) (A := B) C.op :=
  g.sections d z.rows.turn fun j => by
    obtain ⟨q,hq,hc⟩ := z.second_full j
    exact ⟨turn q,hq,hc⟩

def opposite : Family F H C := (z.targetSection d).otherSide g.support

theorem source_iff (i : G) (x : Cˣ) :
    (z.source d).allows i x ↔ R.Label A i (Regular.inside C x) := by
  let := Module.Finite.of_basis f.source.2
  exact Supports.Section.family_iff _ _ _ _

theorem opposite_iff (j : H) (x : Cˣ) :
    (z.opposite d).allows j x ↔ R.flip.Label B j (turn (Regular.inside C x⁻¹)) := by
  let := Module.Finite.of_basis g.source.2
  exact Supports.Section.second_iff _ _ _ _

theorem spans (h : Balanced f.support g.support C) :
    Spanning (z.source d).coeff ∧ Spanning (z.opposite d).coeff :=
  ⟨f.support.spanning _ h.1,(z.targetSection d).second_span _ h.2⟩

end Record

end GI.Auxiliary.Common.Regular
