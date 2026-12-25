module

public import Isomorphism.LogSquared.CoordinateRAM.PointFormal
public import GIMachine.Quartic.Affine.Short.Swaps

@[expose] public section

/-! # Restrict the lifted permutation to the four subsets and fix the complement -/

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
    (hn : Num Γ n) (seen : Visible Γ B)

include seen in
theorem outsideBits {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (x : ∀ i, Fin (n (e i))) (hx : Num Δ (fun i => (x i).val)) :
    Num Δ (fun i => bit (x i ∉ Atoms.letters (B (e i)))) := by
  apply (fixedFamily (fun i j => x i ∉ B (e i) j)
    (fun j => bit_not (seen inc j x hx))).congr
  intro i
  exact congrArg bit (propext (by simp [Atoms.letters]))

set_option maxHeartbeats 500000 in
include hn seen in
theorem plainTable (J : ∀ i, Subgroup (Perm (n i)))
    (u : ∀ i, Atoms.stabilizer (B i) (J i)) (hu : Scan.Table Γ (fun i => (u i).val)) :
    Scan.Table Γ (fun i => Atoms.plain (B i) (Atoms.read (B i) (J i) (u i))) := by
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have v := Num.finIndex Γ n
  apply Scan.table hn
  let P := fun z : Σ i, Fin (n i) => z.2 ∉ Atoms.letters (B z.1)
  apply cases_word (P := P) (outsideBits B seen inc Sigma.snd v)
  · exact (v.reindex (@Subtype.val _ P)).congr fun i =>
      congrArg Fin.val (Atoms.plain_out _ _ _ i.property).symm
  · have w := (hu.liftFin n).apply (j := Sigma.snd) v
    exact (w.reindex (@Subtype.val _ (fun z => ¬P z))).congr fun i =>
      congrArg Fin.val (Atoms.plain_read _ _ _ _ (not_not.mp i.property)).symm

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
