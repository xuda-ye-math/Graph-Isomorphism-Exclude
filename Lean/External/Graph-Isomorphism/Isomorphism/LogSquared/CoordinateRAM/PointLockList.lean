module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockAccess

@[expose] public section

/-! # Check each rank in a frame list, including repeated entries -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

open GI.LogSquared.Models
namespace Roster
variable {X Y : α → Type} {v : ∀ i, CoverTable (X i)} {f : ∀ i, CoverTable (Y i)}
    {x : ∀ i, List (X i) × List (Y i)}

open GI.RAM.First.Quartic.LabelScheme

theorem entry (s : List ℕ) (j : Fin s.length) :
    field (Codec.nat.list.put s) (j.val+1) = s.get j := by
  change field (Codec.nat.put s.length ++ fields s) _ = _
  rw [field_succ,field_fields s j.val j.isLt]
  rfl

theorem listAll (l : ∀ i, List (X i)) (p : ∀ i, X i → Prop)
    (w : Word Γ (fun i => Codec.nat.list.put ((l i).map (rank (v i)))))
    (test : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ y : ∀ i, X (e i), Num Δ (fun i => rank (v (e i)) (y i)) →
        Num Δ (fun i => bit (p (e i) (y i)))) :
    Num Γ (fun i => bit (∀ y ∈ l i, p i y)) := by
  let n := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have len : Num Γ n := (count w).congr fun _ => List.length_map _
  have r : Num (Γ.bindFin n) (fun z => rank (v z.1) ((l z.1).get z.2)) := by
    apply ((w.liftFin n).field ((Num.finIndex Γ n).add (Num.const _ 1))).congr
    intro z
    have a := entry ((l z.1).map (rank (v z.1))) (z.2.cast (List.length_map _).symm)
    simpa only [Fin.val_cast,List.get_eq_getElem,List.getElem_map] using a
  have ht := test inc (fun z => (l z.1).get z.2) r
  exact (bit_forall (q := fun i j => p i ((l i).get j)) len ht).congr
    fun i => congrArg bit (propext List.forall_mem_iff_get.symm)

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
