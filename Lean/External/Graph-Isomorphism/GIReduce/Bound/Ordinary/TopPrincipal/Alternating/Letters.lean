module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Laws
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LocalPerm
public import GITheory.Group.Simple.Alternating.Outer

@[expose] public section

/-!
# Letters of a selected alternating factor

A chosen natural model identifies each simple factor of alternating
degree at least seven. The transport of its letters is unique and
contravariant, matching the right action on the matrix modules.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    (z : Selection B)

abbrev isAlternating (i : z.family.I) := GI.Simple.NaturalAlternating (z.family.T i)

theorem alternating_stable (g : N.G) (i : z.family.I) :
    z.isAlternating (z.π g i) ↔ z.isAlternating i := by
  constructor
  · rintro ⟨n,hn,⟨e⟩⟩
    exact ⟨n,hn,⟨(z.factorEquiv g i).trans e⟩⟩
  · rintro ⟨n,hn,⟨e⟩⟩
    exact ⟨n,hn,⟨(z.factorEquiv g i).symm.trans e⟩⟩

abbrev lettersOf (i : z.family.I) (hi : z.isAlternating i) := Fin hi.choose

def letterModel (i : z.family.I) (hi : z.isAlternating i) :
    z.family.T i ≃* alternatingGroup (z.lettersOf i hi) :=
  Classical.choice hi.choose_spec.2

theorem letterSeven (i : z.family.I) (hi : z.isAlternating i) :
    7 ≤ Nat.card (z.lettersOf i hi) := by
  rw [lettersOf,Nat.card_fin]
  exact hi.choose_spec.1

variable (g : N.G) (i j : z.family.I) (h : z.π g i = j)
    (hi : z.isAlternating i) (hj : z.isAlternating j)

def letterQuotient :
    alternatingGroup (z.lettersOf j hj) ≃* alternatingGroup (z.lettersOf i hi) :=
  ((z.letterModel j hj).symm.trans (z.factorEquivAt g i j h).symm).trans (z.letterModel i hi)

theorem letter_exists :
    ∃ e : z.lettersOf j hj ≃ z.lettersOf i hi, e.altCongrHom = z.letterQuotient g i j h hi hj := by
  have hj₇ := z.letterSeven j hj
  have hi₇ := z.letterSeven i hi
  exact (GI.Alternating.natural hj₇ (GI.Alternating.same_degree (by omega) (by omega)
    (z.letterQuotient g i j h hi hj)) _).exists

def letterMove : z.lettersOf j hj ≃ z.lettersOf i hi :=
  (z.letter_exists g i j h hi hj).choose

theorem letterMove_equiv :
    (z.letterMove g i j h hi hj).altCongrHom = z.letterQuotient g i j h hi hj :=
  (z.letter_exists g i j h hi hj).choose_spec

theorem letterMove_apply (t : alternatingGroup (z.lettersOf j hj)) :
    (z.letterModel j hj).symm t =
      z.factorEquivAt g i j h
        ((z.letterModel i hi).symm ((z.letterMove g i j h hi hj).altCongrHom t)) := by
  rw [z.letterMove_equiv,letterQuotient,MulEquiv.trans_apply,MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]

end GI.Vector.Affine.Frame.Selection
