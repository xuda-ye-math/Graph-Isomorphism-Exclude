module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Kernel
public import GITheory.Abelian.Types.RegularCopies
public import GITheory.Abelian.Types.RegularSize

@[expose] public section

/-!
# The regular probe preserves the simple dimension

The new carrier is the image algebra, with dimension at most the
square of a simple dimension. Its identity operator is a nonzero
vector, and its action is homogeneous with the same simple summand.
-/

namespace GI.Vector.Homogeneous.Relative

noncomputable section

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Abelian.Types Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

include A in
theorem probe_nontrivial : Nontrivial N.V := by
  obtain ⟨D,_,_⟩ := A.model
  have := D.simple.nontrivial
  exact D.diagonal_injective.nontrivial

variable (D : Split.Model A.linear A.top.ker)

theorem probe_equivariant (g : A.output.ker) (x : Fin D.l → D.U) :
    D.e (fun i => (D.action.comap A.probeRead).act g (x i)) =
      A.probeAction.act g (D.e x) :=
  (D.equivariant (A.probeRead g) x).trans (A.acts g.val (D.e x))

theorem probe_simple : (D.action.comap A.probeRead).Simple := by
  intro V hv
  apply D.action_simple V
  intro g
  obtain ⟨x,rfl⟩ := A.probeRead_onto g
  exact hv x

theorem probe_dimension : finrank (ZMod p) A.probeAction.operators ≤ u^2 := by
  obtain ⟨D,_,hd⟩ := A.model
  have := D.finite
  exact (Regular.size D.e (A.probe_equivariant D) D.pos).trans_eq (congrArg (·^2) hd)

abbrev probeTop : A.probeImage →* Unit := 1

def probeKernelIso : A.probeTop.ker ≃* A.top.ker :=
  (MulEquiv.ofBijective A.probeTop.ker.subtype
    ⟨A.probeTop.ker.subtype_injective,fun g => ⟨⟨g,rfl⟩,rfl⟩⟩).trans A.probeIso

theorem probe_model :
    ∃ B : Split.Model (Regular.action A.probeAction) A.probeTop.ker,
      Function.Injective B.σ ∧ finrank (ZMod p) B.U = u := by
  have := A.probe_nontrivial
  obtain ⟨D,hi,hd⟩ := A.model
  obtain ⟨m,hm,f,hf⟩ := Regular.copies D.e (A.probe_equivariant D) (A.probe_simple D)
  let θ := D.σ.comp A.probeKernelIso.toMonoidHom
  have hs : GI.Linear.Irreducible θ := by
    refine ⟨D.simple.nontrivial,fun W hw => D.simple.invariant W ?_⟩
    intro k
    obtain ⟨a,rfl⟩ := A.probeKernelIso.surjective k
    exact hw a
  refine ⟨{ U := D.U, σ := θ, simple := hs, l := m, pos := hm, e := f, equivariant := ?_ },
    hi.comp A.probeKernelIso.injective,hd⟩
  rintro ⟨k,hk⟩ x
  obtain ⟨g,rfl⟩ := A.probeAction.left.rangeRestrict_surjective k
  change f (fun i => D.σ (A.probeIso (A.probeAction.left.rangeRestrict g)⁻¹) (x i)) = _
  rw [map_inv,A.probeIso_apply]
  exact hf g x

end

end GI.Vector.Homogeneous.Relative
