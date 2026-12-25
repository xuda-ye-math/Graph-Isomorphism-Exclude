module

public import GITheory.Group.Geck.LongMatrices

@[expose] public section

/-!
# From integral root data to the common long-root chart

The coordinate isomorphism intertwines both signs. No choice of
normalization or rescaling of the strings is needed.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (i : b.support) (E : Type*) [Field E]
open Matrix
open scoped Classical
variable [Fintype ι] [P.IsReduced]
variable {E}
variable {i} (h : Long P i)

omit [Fintype ι] [P.IsReduced] in
private theorem away {k : ι} (hl : -1 ≤ P.pairing k i) (hu : P.pairing k i ≤ 1) :
    k ≠ i.val ∧ k ≠ P.reflectionPerm i i := by
  constructor
  · rintro rfl; rw [P.pairing_same] at hu; omega
  · rintro rfl; rw [reflect,P.pairing_same] at hl; omega

omit [Fintype ι] [P.IsReduced] in
theorem coordinates_apply (x : Index b → E) : coordinates h E x = read i x := rfl

theorem upper (a : E) (x : Index b → E) :
    coordinates h E (positive i a x) =
    Chevalley.upper (cartan i E) (Pairs i E) a (coordinates h E x) := by
  simp only [coordinates_apply,Chevalley.upper_apply,Chevalley.step,read]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · simp [positive_right h,read]
  · simp [positive_right h,opposite]
  · simp [positive_left]
  · funext j; simp [positive_left,j.property]
  · funext j
    have hw := j.property
    have hj := (away (i := i) (k := j.val) (by omega) (by omega)).1
    simp [positive_right h,hj,hw]
  · funext j
    have hw := j.property
    have hs := reflect P i j.val
    have hj := (away (i := i) (k := P.reflectionPerm i j.val) (by omega) (by omega)).1
    simp [positive_right h,hj,hs,hw]
  · funext j
    have hw := j.property
    have hj := (away (i := i) (k := j.val) (by omega) (by omega)).1
    simp [positive_right h,hj,hw]

theorem lower_chart (a : E) (x : Index b → E) :
    coordinates h E (negative i a x) =
    Chevalley.lower (cartan i E) (Pairs i E) a (coordinates h E x) := by
  simp only [coordinates_apply,Chevalley.lower_apply,read]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · simp [negative_right h,Ne.symm (opposite P i)]
  · simp [negative_right h,read]
  · simp [negative_left]
  · funext j; simp [negative_left,j.property]
  · funext j
    have hw := j.property
    have hj := (away (i := i) (k := j.val) (by omega) (by omega)).2
    simp [negative_right h,hj,hw]
  · funext j
    have hw := j.property
    have hj := (away (i := i) (k := j.val) (by omega) (by omega)).1
    simp [negative_right h,hj,reflect,hw]
  · funext j
    have hw := j.property
    have hj := (away (i := i) (k := j.val) (by omega) (by omega)).2
    simp [negative_right h,hj,hw]

end GI.Geck
end
