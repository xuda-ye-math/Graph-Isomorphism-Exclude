module

public import Isomorphism.First.Enumeration.Mixed.Atoms.Catalog

@[expose] public section

/-!
# A transversal for the retained letters of a small slot

On a recognized slot the reading only uses the action on the union of
the four subsets and one sign. The subgroup fixing those letters and
having positive sign can therefore replace the full projective kernel.
Its index is bounded by the number of injective partial images times two.
-/

noncomputable section

namespace GI.Vector.Source.Atoms

open Equiv

variable {S Ω : Type} [Group S] [Fintype Ω] [DecidableEq Ω]
    (π : S →* Perm Ω) (B : Fin 4 → Finset Ω)

def fixes : Subgroup S where
  carrier := {g | Perm.sign (π g) = 1 ∧ ∀ x ∈ letters B, π g x = x}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change Perm.sign (π (g * h)) = 1 ∧ _
    rw [map_mul,map_mul,hg.1,hh.1,one_mul]
    refine ⟨rfl,fun x hx => ?_⟩
    rw [Perm.mul_apply,hh.2 x hx,hg.2 x hx]
  inv_mem' {g} hg := by
    change Perm.sign (π g⁻¹) = 1 ∧ _
    rw [map_inv,map_inv,hg.1,inv_one]
    exact ⟨rfl,fun x hx => (π g).symm_apply_eq.mpr (hg.2 x hx).symm⟩

theorem fix_stabilizer (g : S) (hg : g ∈ fixes π B) :
    π g ∈ stabilizer B π.range := by
  refine (mem_stabilizer _ _ _).mpr ⟨⟨g,rfl⟩,fun i x => ?_⟩
  have h : ∀ y ∈ B i, π g y = y :=
    fun y hy => hg.2 y (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hy⟩)
  constructor
  · intro hx
    have he := (π g).injective (h _ hx)
    rwa [he] at hx
  · intro hx
    rwa [h _ hx]

private def signature (g : S) : (↥(letters B) → Ω) × ℤˣ :=
  (fun x => π g x, Perm.sign (π g))

private theorem signature_eq (g h : S) :
    signature π B g = signature π B h ↔ g⁻¹ * h ∈ fixes π B := by
  change _ ↔ Perm.sign (π (g⁻¹ * h)) = 1 ∧ ∀ x ∈ letters B, π (g⁻¹ * h) x = x
  rw [map_mul,map_inv,map_mul,map_inv,inv_mul_eq_one]
  constructor
  · intro he
    refine ⟨congrArg Prod.snd he,fun x hx => ?_⟩
    apply (π g).symm_apply_eq.mpr
    exact (congrFun (congrArg Prod.fst he) ⟨x,hx⟩).symm
  · rintro ⟨hs,hf⟩
    refine Prod.ext (funext fun x => ?_) hs
    exact ((π g).symm_apply_eq.mp (hf x.val x.property)).symm

theorem fixes_index :
    (fixes π B).index ≤ 2 * Fintype.card Ω ^ (letters B).card := by
  let K := fixes π B
  let f : S ⧸ K → (↥(letters B) → Ω) × ℤˣ := Quotient.lift (signature π B)
    (fun g h hg => (signature_eq π B _ _).mpr (QuotientGroup.eq.mp (Quotient.sound hg)))
  have hf : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y fun g h hg => ?_
    exact QuotientGroup.eq.mpr ((signature_eq π B g h).mp hg)
  rw [Subgroup.index_eq_card]
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_units_int,
    Fintype.card_fun,Fintype.card_coe,Nat.mul_comm]

end GI.Vector.Source.Atoms
