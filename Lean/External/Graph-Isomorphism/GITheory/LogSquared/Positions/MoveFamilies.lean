module

public import GITheory.LogSquared.Positions.MoveFamily

@[expose] public section

/-!
# Transitive rotations and the price of each fiber
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Family
variable {J : Type} {T : J → Type} [∀ j, Group (T j)] {b c : ℕ}
    (A : ∀ j, Family (T j) b c)

variable [DecidableEq J]

theorem place_conj (q : ∀ j, T j) (j : J) (x : T j) :
    MulAut.conj q (Pi.mulSingle j x) = Pi.mulSingle j (MulAut.conj (q j) x) := by
  funext l
  by_cases h : l = j
  · subst l; simp [MulAut.conj_apply]
  simp [MulAut.conj_apply,Pi.mulSingle_eq_of_ne h]

theorem rotate (q : ∀ j, T j) (σ : ∀ j, Equiv.Perm (Fin (A j).count))
    (h : ∀ j, (A j).blocks.Rotates (q j) (σ j)) :
    (combined A).Rotates q (Equiv.sigmaCongrRight σ) := by
  rintro ⟨j,i⟩
  change ((place A ⟨j,i⟩).range.map (MulAut.conj q).toMonoidHom) =
    (place A ⟨j,σ j i⟩).range
  have he : (MulAut.conj q).toMonoidHom.comp (MonoidHom.mulSingle T j) =
      (MonoidHom.mulSingle T j).comp (MulAut.conj (q j)).toMonoidHom :=
    MonoidHom.ext (place_conj q j)
  unfold place
  simp only [MonoidHom.range_comp,map_map,he]
  rw [← map_map,h j i]

theorem transit : (combined A).Transitive Sigma.fst := by
  rintro ⟨j,i⟩ ⟨k,l⟩ (rfl : k = j)
  let z : ∀ j, Fin (A j).count := fun j => (first A j).2
  choose q σ he hs using fun t => (A t).transitive (Function.update z _ i t)
    (Function.update z _ l t)
  refine ⟨q,Equiv.sigmaCongrRight σ,?_,rotate A q σ hs⟩
  have h := he k
  simp only [Function.update_self] at h
  simp only [Equiv.sigmaCongrRight_apply,h]

variable [Fintype J]

omit [DecidableEq J] in
theorem card (j : J) :
    (Blocks.siblings Sigma.fst (first A j)).card = (A j).count := by
  classical
  let k : Fin (A j).count ↪ Indices A := ⟨fun x => ⟨j,x⟩,fun _ _ he => by simpa using he⟩
  have he : Blocks.siblings Sigma.fst (first A j) = Finset.univ.map k := by
    ext ⟨l,i⟩
    rw [Blocks.member,Finset.mem_map]
    constructor
    · intro (h : l = j)
      subst l
      exact ⟨i,Finset.mem_univ _,rfl⟩
    rintro ⟨x,_,h⟩
    exact (congrArg Sigma.fst h).symm
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

end Family
end Movement

end GI.LogSquared.Positions
end

