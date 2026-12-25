module

public import Isomorphism.LogSquared.CoordinateRAM.PointPatternAction

@[expose] public section

/-! # Compare signed formal images by a sign test and pointwise agreement -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Source GI.RAM.First.Affine.Chart
open scoped _root_.Classical

namespace Support
variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))

open GI.Vector.Affine

theorem sameImage {m : ℕ} (b : Fin 4 → Finset (Fin m)) (J : Subgroup (Perm m))
    (g h : Atoms.stabilizer b J) :
    ((g.val * h.val⁻¹).sign = 1 ∧ ∀ j x, x ∈ b j → (g.val * h.val⁻¹) x = x) ↔
      (SmallImage.regular (Atoms.read b J)).act 1 g =
        (SmallImage.regular (Atoms.read b J)).act 1 h := by
  change _ ↔ 1 * Atoms.toFormal b J g = 1 * Atoms.toFormal b J h
  conv_rhs => rw [one_mul,one_mul,← mul_inv_eq_one,← map_inv,← map_mul,Atoms.ker_iff]
  apply and_congr_right
  intro _
  constructor
  · intro p x hx
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact p j x hj
  · intro p j x hx
    exact p x (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)

theorem agreement (hn : Num Γ n) (seen : Visible Γ B) (J : ∀ i, Subgroup (Perm (n i))) :
    Seed.Matches Γ (fun i => SmallImage.regular (Atoms.read (B i) (J i))) (fun _ => 1)
      (fun i => (Atoms.stabilizer (B i) (J i)).subtype) := by
  intro β Δ e r hr g h hg hh
  let k := fun z => n (e z)
  have hk := hn.pull e r hr
  let t := fun z => (g z).val * (h z).val⁻¹
  have ht : Scan.Table Δ t := hg.mul (hh.inv hk) hk
  have inc : Inclusion Γ (Δ.bindFin k) (fun z => e z.1) := ⟨some ∘ r,fun i z => hr i z.1⟩
  have v := Num.finIndex Δ k
  have p := bit_eq_num ((ht.liftFin k).apply (j := Sigma.snd) v) v
  have fixes (j : Fin 4) :
      Num Δ (fun z => bit (∀ x, x ∈ B (e z) j → t z x = x)) := by
    apply bit_forall (n := k) hk
    apply (bit_not (bit_and (seen inc j Sigma.snd v) (bit_not p))).congr
    intro z
    exact congrArg bit (propext (by simp only [not_and,not_not,Fin.ext_iff]))
  apply (bit_and (evenTable hk ht)
    (fixedFamily (fun z j => ∀ x, x ∈ B (e z) j → t z x = x) fixes)).congr
  exact fun z => congrArg bit (propext (sameImage _ _ (g z) (h z)))

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
