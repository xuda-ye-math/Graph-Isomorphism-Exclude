module

public import GITheory.Group.Height.Outer.Geck.Line.Lift
public import GITheory.Group.Height.Outer.Geck.Line.Generator
public import GITheory.Group.Height.Outer.Geck.Bruhat.Basic

@[expose] public section

/-!
# Independence of the root subgroups

In characteristic zero the homogeneous adjoint space of a root has
dimension one. The cubic expansions identify the exponential lines.
Lifting both frames to a common characteristic-zero field and using
the integral pivot then gives the result in every characteristic.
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

namespace Frame

theorem root_le_zero [CharZero K] (C D : Frame b K j) : C.root ≤ D.root := by
  obtain ⟨r,he⟩ := adjoint_line j D.generator_mem D.generator_degree D.generator_ne
    C.generator_mem C.generator_degree
  rintro _ ⟨x,rfl⟩
  refine ⟨x*r,matrix_injective ?_⟩
  rw [element_exp,element_exp,he,smul_smul]

theorem root_le_root (C D : Frame b k j) : C.root ≤ D.root := by
  obtain ⟨L,_,_,⟨t⟩⟩ := Specialization.exists_lift k
  obtain ⟨C',hc⟩ := exists_lift t C
  obtain ⟨D',hd⟩ := exists_lift t D
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := t.onto x
  exact hd.descend (hc.element ha) (root_le_zero C' D' ⟨a,rfl⟩)

theorem root_eq (C D : Frame b k j) : C.root = D.root :=
  le_antisymm (root_le_root C D) (root_le_root D C)

theorem conj_root (C : Frame b K j) (g : monomial b K) :
    conjSub g.val C.root = (frame b K (P.weylGroupToPerm (weylHom b K g) j)).root := by
  rw [← (C.move g).root_eq]
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,C.move_element g a⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,⟨a,rfl⟩,(C.move_element g a).symm⟩

theorem simple_root (i : b.support) (minus : Bool) (x : Rep b K) :
    x ∈ (frame b K (source i minus)).root ↔ ∃ a, simpleElement i minus a = x := by
  rw [root_eq _ (simple K i minus),mem_root]
  simp only [simple_element]

end Frame
end GI.Geck.Bruhat
