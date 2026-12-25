module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Attachment
public import GIReduce.Vector.Affine.Entries.Number
public import GITheory.Bound.Intersection.ComputedLifts

@[expose] public section

/-!
# Restricting a local cell to a prescribed old top

A paired stabilizer chain computes both one conditional lift in the
cell and generators for the trivial-top part of its subgroup. Compress
the kernel in the original domain before making independent copies.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.FiniteAlgebra.Transport

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

def projectLifts (s : List N.G) : Lifts A.output (listGroup s) :=
  Lifts.compute N.numbered.toPerm (MonoidHom.id _) N.numberedDomain.faithful
    Function.injective_id A.output s

variable (b : N.Clipped)

def projectCellPick (q : Equiv.Perm (Fin t)) : N.G :=
  match b.data with
  | none => 1
  | some c => (A.projectLifts c.generators).representative c.rep q

theorem projectCellPick_mem {q : Equiv.Perm (Fin t)}
    (hq : q ∈ A.output '' answers b.data) :
    A.projectCellPick b q ∈ answers b.data ∧ A.output (A.projectCellPick b q) = q := by
  unfold projectCellPick
  cases hb : b.data with
  | none =>
    rw [hb] at hq
    obtain ⟨_,h,_⟩ := hq
    contradiction
  | some c =>
    rw [hb] at hq
    change q ∈ A.output '' RightSet (listGroup c.generators) c.rep at hq
    rw [project_coset] at hq
    exact ⟨(A.projectLifts _).representative_mem hq,(A.projectLifts _).representative_maps hq⟩

def projectKernel : List N.G :=
  N.domain.reduce (match b.data with
    | none => []
    | some c => (A.projectLifts c.generators).kernel)

theorem projectKernel_short : (A.projectKernel b).length ≤ (Fintype.card P)^2 :=
  N.domain.reduce_bound _

theorem projectKernel_eq {c : GeneratorCoset N.G} (hb : b.data = some c) :
    listGroup (A.projectKernel b) = listGroup c.generators ⊓ A.output.ker := by
  rw [projectKernel,N.domain.reduce_eq,hb]
  exact (A.projectLifts c.generators).kernel_eq

theorem projectKernel_iff {g : N.G} (hg : g ∈ answers b.data) (k : N.G) :
    k ∈ listGroup (A.projectKernel b) ↔ k*g ∈ answers b.data ∧ A.output k = 1 := by
  cases hb : b.data with
  | none => rw [hb] at hg; contradiction
  | some c =>
    rw [hb] at hg
    change g ∈ RightSet (listGroup c.generators) c.rep at hg
    change _ ↔ k*g ∈ RightSet (listGroup c.generators) c.rep ∧ _
    rw [A.projectKernel_eq b hb,Subgroup.mem_inf,MonoidHom.mem_ker,
      rightSet_eq_of_mem hg,mul_mem_rightSet]

end GI.Vector.Homogeneous.Relative
