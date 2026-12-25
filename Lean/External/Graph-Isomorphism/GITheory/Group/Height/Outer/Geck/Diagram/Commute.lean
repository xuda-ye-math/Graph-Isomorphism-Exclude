module

public import GITheory.Group.Height.Outer.Geck.Line.Lift
public import GITheory.Group.Height.Outer.Geck.Line.Generator

@[expose] public section

/-!
# Commuting root groups

When the sum is neither zero nor a root, the homogeneous bracket
must vanish. The root elements are then commuting exponentials in
characteristic zero. Their compatible lifts establish commutation
over every field.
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
    {i : ι}

attribute [local instance 100] LieRing.ofAssociativeRing

theorem Frame.commutes_element [CharZero K] (C : Frame b K i) (a : K) {A : Mat b K}
    (h : Commute A C.generator) : Commute A (matrix (C.element a)) := by
  rw [expansion]
  exact (((Commute.one_right A).add_right (h.smul_right a)).add_right
    ((h.pow_right 2).smul_right _)).add_right ((h.pow_right 3).smul_right _)

theorem frame_commute_zero [CharZero K]
    (hi : P.root i + P.root j ∉ Set.range P.root) (hn : P.root i + P.root j ≠ 0)
    (C : Frame b K i) (D : Frame b K j) (a c : K) :
    Commute (C.element a) (D.element c) := by
  have h : Commute C.generator D.generator := by
    apply sub_eq_zero.mp
    by_contra he
    obtain ⟨l,hl⟩ := adjoint_root_of_ne
      ((adjoint b K).lie_mem C.generator_mem D.generator_mem)
      (C.generator_degree.lie D.generator_degree) he hn
    exact hi ⟨l,hl.symm⟩
  apply matrix_injective
  rw [matrix_mul,matrix_mul]
  exact D.commutes_element c (C.commutes_element a h.symm).symm

theorem frame_commute
    (hi : P.root i + P.root j ∉ Set.range P.root) (hn : P.root i + P.root j ≠ 0)
    (C : Frame b K i) (D : Frame b K j) (a c : K) :
    Commute (C.element a) (D.element c) := by
  obtain ⟨L,_,_,⟨t⟩⟩ := Specialization.exists_lift K
  obtain ⟨U,hu⟩ := Frame.exists_lift t C
  obtain ⟨V,hv⟩ := Frame.exists_lift t D
  obtain ⟨x,hx⟩ := t.onto a
  obtain ⟨y,hy⟩ := t.onto c
  have he := (hu.element hx).mul (hv.element hy)
  rw [(frame_commute_zero hi hn U V x y).eq] at he
  exact he.unique ((hv.element hy).mul (hu.element hx))

theorem simple_commute (i j : b.support) (s t : Bool)
    (h : P.root (source i s) + P.root (source j t) ∉ Set.range P.root)
    (hn : P.root (source i s) + P.root (source j t) ≠ 0)
    (a c : K) : Commute (simpleElement i s a) (simpleElement j t c) := by
  simpa only [Frame.simple_element] using
    frame_commute h hn (Frame.simple K i s) (Frame.simple K j t) a c

end GI.Geck.Bruhat
