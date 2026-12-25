module

public import GITheory.Group.Height.Outer.Geck.Collect.Minimal
public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitData

@[expose] public section

/-!
# Lifting and collecting positive root words

The entire positive subgroup lifts into the characteristic-zero
triangular group. At a least shift its matrix component lies on a
single root line. Multiplication by the inverse of the root element
removes that component without changing the other components of the
same or smaller height. If the parameter specializes to zero, this
step leaves the target word unchanged.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}
    [Fintype ι] [P.IsReduced] {j : ι}
    {μ ν : M} {g h : Rep b K}

namespace Specialization

variable (s : Specialization K k)

def upperImages (b : P.Base) : Subgroup (Rep b k) where
  carrier := {u | ∃ g ∈ group b K, Supported (positiveShifts b) g ∧ s.Paired g u}
  one_mem' := ⟨1,(group b K).one_mem,Supported.one,s.paired_one⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg,hs,hp⟩ ⟨u,hu,ht,hq⟩
    exact ⟨g*u,(group b K).mul_mem hg hu,hs.mul ht (positiveShifts_add b),hp.mul hq⟩
  inv_mem' := by
    rintro _ ⟨g,hg,hs,hp⟩
    exact ⟨g⁻¹,(group b K).inv_mem hg,hs.inv (positiveShifts_add b) (positiveShifts_height b),hp.inv⟩

theorem upper_le : (splitDatum b k).U ≤ s.upperImages b := by
  apply iSup_le
  intro l
  apply iSup_le
  intro hl
  rintro _ ⟨a,rfl⟩
  obtain ⟨C,hC⟩ := Frame.exists_lift s (frame b k l)
  obtain ⟨r,hr⟩ := s.onto a
  exact ⟨C.element r,C.element_mem _,C.positive_support hl _,hC.element hr⟩

variable {s}

omit [P.IsReduced] in
theorem Paired.support {u : Rep b k} {S : Set M} (hp : s.Paired g u) (h : Supported S g) :
    Supported S u := fun i j he => h i j (s.ne (hp.delta i j) he)

omit [P.IsReduced] in
theorem Paired.starts {u : Rep b k} (hp : s.Paired g u) (h : Starts μ g) :
    Starts μ u := fun i j he => h i j (s.ne (hp.delta i j) he)

end Specialization

theorem upper_supported {u : Rep b k} (hu : u ∈ (splitDatum b k).U) :
    Supported (positiveShifts b) u := by
  obtain ⟨L,_,_,⟨t⟩⟩ := Specialization.exists_lift k
  obtain ⟨_,_,hs,hp⟩ := t.upper_le hu
  exact hp.support hs

theorem element_upper (hj : b.IsPos j) (x : k) :
    (frame b k j).element x ∈ (splitDatum b k).U :=
  (le_iSup₂ (f := fun l (_ : (splitDatum b k).pos l) => (splitDatum b k).X l) j hj)
    (show (frame b k j).element x ∈ (splitDatum b k).X j from ⟨x,rfl⟩)

theorem upper_induction (Q : Rep b k → Prop) (one : Q 1)
    (step : ∀ u ∈ (splitDatum b k).U, ∀ j, b.IsPos j →
      (frame b k j).read u ≠ 0 → Starts (P.root j) u →
      Q ((frame b k j).element (-(frame b k j).read u) * u) → Q u)
    {u : Rep b k} (hu : u ∈ (splitDatum b k).U) : Q u := by
  obtain ⟨L,_,_,⟨t⟩⟩ := Specialization.exists_lift k
  obtain ⟨g,hg,hs,hp⟩ := t.upper_le hu
  let A (v : Rep b L) := v ∈ group b L → Supported (positiveShifts b) v →
    ∀ y ∈ (splitDatum b k).U, t.Paired v y → Q y
  suffices A g from this hg hs _ hu hp
  refine matrix_induction A ?_ ?_ g
  · intro _ _ y _ hy
    rwa [hy.eq_one rfl]
  intro v μ hn hl ih hv hs y hy hp
  obtain ⟨hc,hμ⟩ := hs.of_piece hn
  have hm := leading_mem_of_height hv hμ hc hl
  obtain ⟨j,rfl⟩ := adjoint_root hm (piece_homogeneous _ _) hn hc hμ
  have hj := (root_mem_iff b j).mp hc
  let D := frame b k j
  obtain ⟨C,hC⟩ := Frame.exists_lift t D
  obtain ⟨hz,he⟩ := C.cancel hj hv hs hl
  have hnext : Q (D.element (-D.read y) * y) := by
    apply ih _ hz he
    · exact (group b L).mul_mem (C.element_mem _) hv
    · exact (C.positive_support hj _).mul hs (positiveShifts_add b)
    · exact ((splitDatum b k).U).mul_mem (element_upper hj _) hy
    exact (hC.element (t.neg (hC.read hp))).mul hp
  by_cases h0 : D.read y = 0
  · rwa [h0,neg_zero,D.element_zero,one_mul] at hnext
  exact step y hy j hj h0 (hp.starts hl) hnext

end GI.Geck.Bruhat
