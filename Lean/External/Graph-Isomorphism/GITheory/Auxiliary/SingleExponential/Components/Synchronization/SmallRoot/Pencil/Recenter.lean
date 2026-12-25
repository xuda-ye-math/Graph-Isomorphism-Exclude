module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Place

@[expose] public section

/-!
# The change of representative on the base corner

Two occurrences of the same center determine a change of coordinates.
Its field action is prescribed by their quotient in the stabilizer.
Alignment makes it commute with conjugation by the corresponding
witnesses at the two ends of a comparison.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module


variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {b i j k : I} {g h : G}
variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    {L : Place M b α o t}

def rebase (M : Motion F ρ C) (p q : Occurrence ρ b t i) : C b ≃ₐ[F] C b :=
  (M.pull p.atCenter).symm.trans (M.pull q.atCenter)

theorem rebase_pull (M : Motion F ρ C) (p q : Occurrence ρ b t i) (x : C i) :
    rebase M p q (M.pull p.atCenter x) = M.pull q.atCenter x := by
  rw [rebase,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]

theorem rebase_shift (M : Motion F ρ C) (p q : Occurrence ρ b t i) (x : C b) :
    rebase M p q x = M.pull (chain (Place.shift p q).property p.atCenter)
      ((M.pull p.atCenter).symm x) :=
  pull_congr M (Place.shift_eq p q).symm _ _ _

theorem rebase_scalar (M : Motion F ρ C) (p q : Occurrence ρ b t i) {x : C b}
    (hx : x ∈ Subalgebra.center F (C b)) :
    rebase M p q x = M.pull (Place.shift p q).property x := by
  have e : (M.pull p.atCenter).symm x ∈ Subalgebra.center F (C i) := by
    apply Subalgebra.mem_center_iff.mpr
    intro y
    apply (M.pull p.atCenter).injective
    rw [map_mul,map_mul,AlgEquiv.apply_symm_apply,Subalgebra.mem_center_iff.mp hx]
  rw [rebase_shift,pull_chain_center M (Place.shift p q).property p.atCenter e,AlgEquiv.apply_symm_apply]

theorem aligned_change {p p' : Occurrence ρ b t i} {q q' : Occurrence ρ b t j}
    {e : ρ.act i g = j} {u : (C i)ˣ} {s s' : (C b)ˣ}
    (a : Aligned M p.atCenter e q.atCenter u s)
    (a' : Aligned M p'.atCenter e q'.atCenter u s') (x : C b) :
    inner F s'⁻¹ (rebase M p p' x) = rebase M q q' (inner F s⁻¹ x) := by
  obtain ⟨y,rfl⟩ := (M.pull p.atCenter).surjective x
  obtain ⟨z,rfl⟩ := (carry (M.pull e) u).surjective y
  have cancel (v : (C b)ˣ) (w : C b) : inner F v⁻¹ (inner F v w) = w := by
    change (inner F v).symm (inner F v w) = _
    exact AlgEquiv.symm_apply_apply _ _
  rw [rebase_pull, a z, a' z, cancel,cancel,rebase_pull]

namespace Place

variable (L : Place M b α o t)

def includeLabel : α.stabilizer o →* ρ.stabilizer b :=
  Subgroup.inclusion (L.fixes.trans (fieldStab_le M b))

theorem conjugate_inv (a : ρ.stabilizer b) (g : α.stabilizer o) :
    a * L.includeLabel g⁻¹ = L.includeLabel (L.conjugate a g)⁻¹ * a := by
  apply Subtype.ext
  change a.val * g.val⁻¹ = (a.val * g.val * a.val⁻¹)⁻¹ * a.val
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

theorem commute_inv (p q : Occurrence ρ b t i) (e : ρ.act i g = j) :
    shift (L.next p e) (L.next q e) * L.includeLabel (L.name p.idx g)⁻¹ =
      L.includeLabel (L.name q.idx g)⁻¹ * shift p q := by
  apply Subtype.ext
  change _ * (L.name p.idx g).val⁻¹ = (L.name q.idx g).val⁻¹ * _
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← L.commute p q e,mul_inv_cancel_right]

end Place

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
