module

public import Isomorphism.LogSquared.ModelRAM.Reorder

@[expose] public section

/-! # Variable exponents and permutation signs over the selected field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {u : α → Format} {x y : ∀ i, (u i).K}

variable {m : α → ℕ}

theorem Scalar.pow (h : Scalar Γ u x) (s : Supply Γ u) (hm : Num Γ m) :
    Scalar Γ u (fun i => x i ^ m i) := by
  apply scalar_loop s hm (fun i k => x i ^ k) (s.unit.congr fun i => (pow_zero _).symm)
  intro Δ inc w
  exact (w.mul ((h.lift m).weaken inc) ((s.lift m).weaken inc)).congr
    fun _ => (pow_succ ..).symm

open GI.RAM.First.Affine.Single.Letters (sign_count inversions_num)

theorem signed (s : Space Γ u m)
    {p : ∀ i, Equiv.Perm (Fin (m i))} (h : Scan.Table Γ p) :
    Scalar Γ u (fun i => (((p i).sign : ℤ) : (u i).K)) := by
  apply ((s.field.unit.neg s.field).pow s.field (inversions_num s.dim h)).congr
  intro i
  rw [sign_count]
  simp

theorem Space.permutations (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    Scan.Table (Γ.bindFin fun i => (ModelPlay.bijections (m i)).length)
      (fun z => numbering (m z.1) z.2) := by
  let k := fun i => (ModelPlay.bijections (m i)).length
  apply numbered (Γ := Γ.bindFin k) (f := fun z => (ModelPlay.bijections (m z.1)).get z.2)
    (s.bijections pos).entries (s.dim.liftFin k)
  exact fun _ => rfl

end GI.LogSquared.Wide.Wire.ModelPlay
end
