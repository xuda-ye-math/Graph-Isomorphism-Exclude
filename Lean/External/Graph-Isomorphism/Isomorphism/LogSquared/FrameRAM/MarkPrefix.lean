module

public import Isomorphism.LogSquared.FrameRAM.AlignRun
public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRoster
public import Isomorphism.LogSquared.CoordinateRAM.PointLockList

@[expose] public section

/-! # Recognize a legal row by the shortest extra prefix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Positions GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
namespace Marks

variable {I G : Type} [Group G] (A : Named G I) (t m : ℕ)

theorem shortest (x : A.Frame) :
    A.allowed t m x ↔ A.length x ≤ 4*t+m ∧ x.2.length ≤ 4*t ∧
      A.valid (x.1.take (A.length x - 4*t)) := by
  constructor
  · intro h
    refine ⟨A.allowed_length h,?_⟩
    obtain ⟨y,l,hy,_,hv,rfl⟩ := h
    simp only [Named.length,Named.attach,List.length_append] at hy ⊢
    refine ⟨by omega,?_⟩
    rw [List.take_append_of_le_length (by omega)]
    rcases hv with rfl | ⟨i,hi⟩
    · exact Or.inl List.take_nil
    exact Or.inr ⟨i,fun _ hx => hi _ (List.mem_of_mem_take hx)⟩
  rintro ⟨h,hf,hv⟩
  let d := A.length x - 4*t
  refine ⟨(x.1.drop d,x.2),x.1.take d,?_,?_,hv,?_⟩
  · simp only [d,Named.length,List.length_drop] at h ⊢
    omega
  · rw [List.length_take]
    exact (min_le_left _ _).trans (by unfold d; omega)
  simp only [Named.attach,List.take_append_drop]

def same (l : List A.Vectors) (d : ℕ) :=
  ∀ j k : Fin l.length, ¬ (j.val < d ∧ k.val < d ∧ (l.get j).1 ≠ (l.get k).1)

theorem same_iff (l : List A.Vectors) (d : ℕ) :
    same A l d ↔ A.valid (l.take d) := by
  have eq : ∀ v, v ∈ l.take d ↔ ∃ j : Fin l.length, j.val < d ∧ l.get j = v := by
    intro v
    rw [List.mem_take_iff_getElem]
    exact ⟨fun ⟨j,h,e⟩ => ⟨⟨j,(lt_min_iff.mp h).2⟩,(lt_min_iff.mp h).1,e⟩,
      fun ⟨j,h,e⟩ => ⟨j.val,lt_min h j.isLt,e⟩⟩
  constructor
  · intro h
    by_cases he : l.take d = []
    · exact Or.inl he
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨j,hj,rfl⟩ := (eq v).mp hv
    refine Or.inr ⟨(l.get j).1,?_⟩
    intro w hw
    obtain ⟨k,hk,rfl⟩ := (eq w).mp hw
    exact by_contra fun ne => h k j ⟨hk,hj,ne⟩
  rintro h j k ⟨hj,hk,ne⟩
  have a := (eq _).mpr ⟨j,hj,rfl⟩
  rcases h with e | ⟨i,hi⟩
  · simp [e] at a
  exact ne ((hi _ a).trans (hi _ ((eq _).mpr ⟨k,hk,rfl⟩)).symm)

end Marks

end GI.LogSquared.FrameRAM
end
