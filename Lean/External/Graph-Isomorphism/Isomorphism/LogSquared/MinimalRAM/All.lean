module

public import Isomorphism.LogSquared.MinimalRAM.First

@[expose] public section

/-! # Completeness and uniqueness for the tested proposals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



open GI.LogSquared.QuotientChief QuotientChief.Dispatch

variable {m : ℕ} (c : Cover (Fin m))

theorem include_all (K : Subgroup c.denote) (h : Nonabelian c K) :
    ∃ i : Index c, passes c i ∧ image c (proposal c i) = K := by
  let M := K.comap c.project
  obtain ⟨⟨hn,hmin⟩,na⟩ := h
  have mn : M.Normal := hn.comap _
  have e : M.map c.project = K := Subgroup.map_comap_eq_self_of_surjective c.project_surjective K
  have hd : c.denominator ≤ M := c.ker_project.ge.trans (c.project.ker_le_comap K)
  have hp : Group.IsPerfect K := hmin.perfect_subnormal na hn.isSubnormal le_rfl
  have perfect : Group.IsPerfect (sectionGroup c.denominator M) := by
    change Group.IsPerfect (M.map c.project)
    rw [e]
    exact hp
  obtain ⟨i,p⟩ := slot c M hd (e.symm ▸ (show Nonabelian c K from ⟨⟨hn,hmin⟩,na⟩))
  have ce := restores c i M p perfect
  have im : image c (proposal c i) = K := (congrArg (Subgroup.map c.project) ce).trans e
  have q : Position c i (candidate c i) := ce.symm ▸ p
  refine ⟨i,⟨q.spans,(exact_mass c i q.spans).mp q.separate,?_⟩,im⟩
  exact mt (test_comm c i).mp (by rw [im]; exact na)

theorem injective {i j : Index c} (p : passes c i) (q : passes c j)
    (he : image c (proposal c i) = image c (proposal c j)) : i = j := by
  have back : ∀ r, (image c (proposal c r)).comap c.project = candidate c r :=
    fun r => Subgroup.comap_map_eq_self (c.ker_project.le.trans (saturated c r))
  have e : candidate c i = candidate c j :=
    ((back i).symm.trans (congrArg (Subgroup.comap c.project) he)).trans (back j)
  exact exclusive c (position c i p) (e.symm ▸ position c j q)

end GI.LogSquared.MinimalRAM
end
