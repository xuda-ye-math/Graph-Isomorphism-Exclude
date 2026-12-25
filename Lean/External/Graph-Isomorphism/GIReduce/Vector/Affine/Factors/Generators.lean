module

public import GIReduce.Vector.Affine.Factors.System

@[expose] public section

/-!
# Explicit generators of the lifted factors and label stabilizers
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

theorem base_iff (u : w.U) : u.val ∈ w.lift (w.label 1) ↔ u ∈ w.K := by
  have he : w.factor (w.label 1) = w.T := w.shifts.act_one w.T
  rw [lift,mem_comap,image,he,← w.pull,mem_comap]
  constructor
  · rintro ⟨a,ha,e⟩
    exact (show a = w.project u from Subtype.ext e) ▸ ha
  · intro h
    exact ⟨w.project u,h,rfl⟩

theorem base_eq : w.K.map w.U.subtype = w.lift (w.label 1) := by
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact (w.base_iff u).mpr hu
  intro a ha
  let u : w.U := ⟨a,w.upper_le _ ha⟩
  exact ⟨u,(w.base_iff u).mp ha,rfl⟩

theorem moved_lift (g : N.G) :
    (w.lift (w.label 1)).map (MulAut.conj g⁻¹).toMonoidHom = w.lift (w.label g) := by
  have hr (a : N.G) : a ∈ w.lift (w.label 1) ↔ g⁻¹*a*g ∈ w.lift (w.label g) := by
    rw [w.moves (w.label 1) g a,w.label_act,one_mul]
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    change MulAut.conj g⁻¹ a ∈ _
    rw [MulAut.conj_apply,inv_inv]
    exact (hr a).mp ha
  intro a ha
  refine ⟨g*a*g⁻¹,(hr _).mpr ?_,?_⟩
  · simpa [mul_assoc] using ha
  · simp [mul_assoc]

variable [DecidableEq P]

def factorGens (i : w.Index) : List N.G :=
  (w.gens.map w.U.subtype).map (MulAut.conj (w.pos i)⁻¹).toMonoidHom

theorem factorGens_eq (i : w.Index) : listGroup (w.factorGens i) = w.lift i := by
  rw [factorGens,listGroup_map,listGroup_map,w.generated,w.base_eq,w.moved_lift,w.pos_spec]

theorem factorGens_length (i : w.Index) : (w.factorGens i).length ≤ Fintype.card P ^ 2 := by
  rw [factorGens,List.length_map,List.length_map]
  exact w.short

def labelGens (i : w.Index) := N.domain.reduce (Sift.stabilizerList w.labels i N.gens)

theorem labelGens_eq (i : w.Index) : listGroup (w.labelGens i) = w.labels.stabilizer i := by
  rw [labelGens,N.domain.reduce_eq,Sift.stabilizerList_correct,N.generated,top_inf_eq]

theorem labelGens_length (i : w.Index) : (w.labelGens i).length ≤ Fintype.card P ^ 2 :=
  N.domain.reduce_bound _

def localGens (i : w.Index) := asMembers _ (w.labelGens i) (w.labelGens_eq i)

theorem localGens_eq (i : w.Index) : listGroup (w.localGens i) = ⊤ := asMembers_generated _ _ _

theorem localGens_length (i : w.Index) : (w.localGens i).length ≤ Fintype.card P ^ 2 := by
  rw [localGens,asMembers,List.length_map,List.length_attach]
  exact w.labelGens_length _

end GI.Vector.Affine.Job.Seed
