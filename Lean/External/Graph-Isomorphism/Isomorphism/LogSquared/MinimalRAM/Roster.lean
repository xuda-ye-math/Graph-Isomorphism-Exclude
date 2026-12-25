module

public import Isomorphism.LogSquared.MinimalRAM.Tests
public import GITheory.Group.Linear.Residual

@[expose] public section

/-! # An exact roster, with no repetitions and with full preimages -/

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

def chosen := (List.finRange (length c)).filter fun j => decide (passes c j)
def roster := (chosen c).map (proposal c)

def Full (l : List (List c.group)) (P : Subgroup c.denote → Prop) :=
  l.length ≤ m^2 ∧ (l.map (image c)).Nodup ∧
  (∀ s ∈ l, s.length ≤ m^2 ∧ listGroup s = (image c s).comap c.project) ∧
  ∀ N, N ∈ l.map (image c) ↔ P N

theorem membership (i : Index c) : i ∈ chosen c ↔ passes c i := by
  simp [chosen,List.mem_finRange]

theorem complete : Full c (roster c) (Nonabelian c) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [roster,List.length_map]
    apply (List.length_filter_le _ _).trans
    rw [List.length_finRange]
    exact QuotientChief.short c
  · rw [roster,List.map_map]
    refine List.Nodup.map_on ?_ ((List.nodup_finRange _).filter _)
    intro i hi j hj e
    exact injective c ((membership c i).mp hi) ((membership c j).mp hj) e
  · intro s hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact ⟨short_list c i,(Subgroup.comap_map_eq_self
      (c.ker_project.le.trans (saturated c i))).symm⟩
  · intro N
    rw [roster,List.map_map]
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact accepted c i ((membership c i).mp hi)
    · intro h
      obtain ⟨i,p,he⟩ := include_all c N h
      exact List.mem_map.mpr ⟨i,(membership c i).mpr p,he⟩

def IsMinimal (K : Subgroup c.denote) := ∃ _ : K.Normal, MinimalNormal K

theorem radical_free (hr : RadicalFree c.denote) : Full c (roster c) (IsMinimal c) := by
  obtain ⟨a,b,d,h⟩ := complete c
  refine ⟨a,b,d,fun N => (h N).trans ⟨fun e => e.1,fun hN => ⟨hN,?_⟩⟩⟩
  obtain ⟨hn,hm⟩ := hN
  intro ha
  exact hm.nontrivial (hr N hn inferInstance)

end GI.LogSquared.MinimalRAM
end
