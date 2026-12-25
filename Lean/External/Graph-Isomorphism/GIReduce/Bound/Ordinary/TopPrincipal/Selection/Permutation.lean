module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Trace

@[expose] public section

/-!
# Conjugation permutes the slots of a selection

The labels at a perfect step carry a right action. Its permutation
homomorphism uses the inverse group element, giving conjugation in
the usual left action convention. The complete family uses the
disjoint sum of these permutations through the selection trace.
-/

namespace GI.Vector.Affine.Frame

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R} {S : SlotFamily N} {b : ℕ}

theorem StepSelection.permutation {A : N.Advance K a R} (s : StepSelection A S b) :
    ∃ π : N.G →* Equiv.Perm S.I, ∀ g i u, u ∈ S.U (π g i) ↔ g⁻¹ * u * g ∈ S.U i := by
  cases s with
  | abelian u he => exact ⟨1,fun _ i => Empty.elim i⟩
  | perfect u he hs h =>
    refine ⟨u.w.labels.toPerm,?_⟩
    intro g i x
    change x ∈ u.w.lift (u.w.labels.act i g⁻¹) ↔ g⁻¹ * x * g ∈ u.w.lift i
    have hm := u.w.moves (u.w.labels.act i g⁻¹) g x
    rw [u.w.labels.inv_act i g] at hm
    exact hm

theorem SelectionTrace.permutation (s : SelectionTrace B S b) :
    ∃ π : N.G →* Equiv.Perm S.I, ∀ g i u, u ∈ S.U (π g i) ↔ g⁻¹ * u * g ∈ S.U i := by
  induction s with
  | finish he h => exact ⟨1,fun _ i => Empty.elim i⟩
  | @prepend instV instP K he hs A B S T b c s t ih =>
    obtain ⟨σ,hσ⟩ := s.permutation
    obtain ⟨τ,hτ⟩ := ih
    refine ⟨(Equiv.Perm.sumCongrHom S.I T.I).comp (σ.prod τ),?_⟩
    rintro g (i|i) u
    · exact hσ g i u
    exact hτ g i u

namespace Selection

variable (z : Selection B)

/-- The permutation of the selected perfect factors under conjugation. -/
noncomputable def π : N.G →* Equiv.Perm z.family.I :=
  z.trace.permutation.choose

theorem mem_π (g : N.G) (i : z.family.I) (u : N.G) :
    u ∈ z.family.U (z.π g i) ↔ g⁻¹ * u * g ∈ z.family.U i :=
  z.trace.permutation.choose_spec g i u

theorem U_π (g : N.G) (i : z.family.I) :
    z.family.U (z.π g i) = (z.family.U i).map (MulAut.conj g).toMonoidHom := by
  ext u
  rw [z.mem_π,Subgroup.mem_map_equiv,MulAut.conj_symm_apply]

end Selection
end GI.Vector.Affine.Frame
