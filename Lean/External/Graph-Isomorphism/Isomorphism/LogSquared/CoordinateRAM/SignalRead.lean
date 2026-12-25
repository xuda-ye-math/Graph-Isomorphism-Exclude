module

public import Isomorphism.LogSquared.CoordinateRAM.SignalColors

@[expose] public section

/-! # Total parity and the fifteen nonzero membership patterns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native GI.Vector.Source
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))
    (seen : ∀ j, Num (Γ.bindFin n) (fun z => bit (z.2 ∈ B z.1 j)))
    (c : Atoms.Color)

variable (hn : Num Γ n) (J : ∀ i, Subgroup (Equiv.Perm (Fin (n i))))
    (u : ∀ i, Atoms.stabilizer (B i) (J i)) (t : Scan.Table Γ (fun i => (u i).val))

private theorem implies {P Q : α → Prop}
    (p : Num Γ (fun i => bit (P i))) (q : Num Γ (fun i => bit (Q i))) :
    Num Γ (fun i => bit (P i → Q i)) :=
  (bit_not (bit_and p (bit_not q))).congr fun _ =>
    congrArg bit (propext (by rw [not_and,not_not]))

include seen hn t

theorem passesColor :
    Num Γ (fun i => bit (Observation.passes (B i) (J i) (u i) c)) := by
  have k := colorCount B seen c hn
  have big : Num Γ (fun i => bit (5 ≤ Fintype.card (Atoms.Atom (B i) c))) :=
    (bit_isZero ((Num.const Γ 5).sub k)).congr fun _ =>
      congrArg bit (propext Nat.sub_eq_zero_iff_le)
  have v := colorTable B seen c hn J u t
  exact bit_and (implies big (evenTable hn v)) (implies (bit_not big) (identityTable hn v))

theorem readsSignal : Num Γ (fun i => bit (signalOk (B i) (J i) (u i))) := by
  have each := fixedFamily (fun i d => Observation.passes (B i) (J i) (u i) d)
    (fun d => passesColor B seen d hn J u t)
  exact (bit_and (evenTable hn t) each).congr fun _ =>
    congrArg bit (propext (Observation.signal_iff _ _ _).symm)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
