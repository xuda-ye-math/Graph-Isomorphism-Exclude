module

public import GITheory.LogSquared.Positions.Catalogue
public import GITheory.LogSquared.Positions.Stabilizers

@[expose] public section

/-!
# Reciprocal tests in catalogue order

The mathematical frame bound uses one basis of each annihilator. The
algorithm only needs the resulting stabilizer. Filter the two displayed
alphabets instead of asking for coordinates in a chosen subspace basis.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I) (B : A.Catalogue)

open scoped Classical
def listedDual (x : A.Frame) : A.Frame :=
  (B.vectors.filter fun v => decide (v.2 ∈ (A.dual x v.1).dualCoannihilator),
   B.forms.filter fun f => decide (f.2 ∈ (A.primal x f.1).dualAnnihilator))

theorem primal_listed (x : A.Frame) (i : I) :
    A.primal (A.listedDual B x) i = (A.dual x i).dualCoannihilator := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    exact (decide_eq_true_iff.mp (List.mem_filter.mp
      (show Sigma.mk i v ∈ (A.listedDual B x).1 from hv)).2)
  intro v hv
  apply Submodule.subset_span
  change Sigma.mk i v ∈ (A.listedDual B x).1
  exact List.mem_filter.mpr ⟨B.listed _,decide_eq_true hv⟩

theorem dual_listed (x : A.Frame) (i : I) :
    A.dual (A.listedDual B x) i = (A.primal x i).dualAnnihilator := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro f hf
    exact (decide_eq_true_iff.mp (List.mem_filter.mp
      (show Sigma.mk i f ∈ (A.listedDual B x).2 from hf)).2)
  intro f hf
  apply Submodule.subset_span
  change Sigma.mk i f ∈ (A.listedDual B x).2
  exact List.mem_filter.mpr ⟨B.full _,decide_eq_true hf⟩

theorem listed_row (x : A.Frame) : A.row (A.listedDual B x) = A.test x := by
  unfold row test
  apply iInf_congr
  intro i
  rw [primal_listed,dual_listed,Movement.tested,inf_comm]

theorem listed_length (x : A.Frame) :
    A.length (A.listedDual B x) ≤ Nat.card A.Vectors + Nat.card A.Forms :=
  Nat.add_le_add ((List.length_filter_le _ _).trans B.vectors_le)
    ((List.length_filter_le _ _).trans B.forms_le)


/-- Marks at different sites impose no constraint on one another. -/
def orthogonal (v : A.Vectors) (f : A.Forms) : Prop :=
  ∀ g : A.covectors v.1, Sigma.mk v.1 g = f → g v.2 = 0

theorem same_site (i : I) (v : A.V i) (f : A.covectors i) :
    A.orthogonal ⟨i,v⟩ ⟨i,f⟩ ↔ f v = 0 := by
  constructor
  · exact fun h => h f rfl
  intro h g e
  exact (eq_of_heq (Sigma.mk.inj e).2 : g = f).symm ▸ h

theorem other_site (v : A.Vectors) (f : A.Forms) (h : v.1 ≠ f.1) :
    A.orthogonal v f :=
  fun _ e => False.elim (h (congrArg Sigma.fst e))

theorem vector_iff (x : A.Frame) (v : A.Vectors) :
    v.2 ∈ (A.dual x v.1).dualCoannihilator ↔ ∀ f ∈ x.2, A.orthogonal v f := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h f hf g e
    exact h g (Submodule.subset_span (show Sigma.mk v.1 g ∈ x.2 from e.symm ▸ hf))
  intro h f hf
  have le : A.dual x v.1 ≤ LinearMap.ker (Dual.eval (A.E v.1) (A.V v.1) v.2) :=
    Submodule.span_le.mpr fun g hg => h ⟨v.1,g⟩ hg g rfl
  exact le hf

theorem form_iff (x : A.Frame) (f : A.Forms) :
    f.2 ∈ (A.primal x f.1).dualAnnihilator ↔ ∀ v ∈ x.1, A.orthogonal v f := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h v hv g e
    subst f
    exact h v.2 (Submodule.subset_span (show Sigma.mk v.1 v.2 ∈ x.1 from hv))
  intro h v hv
  have le : A.primal x f.1 ≤ LinearMap.ker f.2 :=
    Submodule.span_le.mpr fun w hw => h ⟨f.1,w⟩ hw f.2 rfl
  exact le hv

end Named

end GI.LogSquared.Positions
end
