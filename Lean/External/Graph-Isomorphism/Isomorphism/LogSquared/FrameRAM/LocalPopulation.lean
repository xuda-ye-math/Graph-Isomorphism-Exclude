module

public import Isomorphism.LogSquared.FrameRAM.LocalLoaded

@[expose] public section

/-! # Counting rows satisfying a readable predicate -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
theorem population {Y : α → Type} (l : ∀ i, CoverTable (Y i))
    (n : Num Γ (fun i => (l i).rows.length)) (f : ∀ i, Y i → Prop)
    (h : Num (Γ.bindFin fun i => (l i).rows.length)
      (fun z => bit (f z.1 ((l z.1).rows.get z.2)))) :
    Num Γ (fun i => Nat.card {x // f i x}) := by
  apply (n.sumFin (f := fun i j => bit (f i ((l i).rows.get j))) h).congr
  intro i
  let _ := Fintype.ofEquiv _ (RegularOrder.number (l i)).symm
  have eq : ∑ j, bit (f i ((l i).rows.get j)) = ∑ x, bit (f i x) :=
    Fintype.sum_equiv (RegularOrder.number (l i)).symm _ _ fun _ => rfl
  rw [eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [bit]

namespace Space
variable (a : Space)
abbrev lineSize (v : a.V) := Nat.card {x // a.onLine v x}

theorem line_card (x : a.V) (h : x ≠ 0) : a.lineSize x = Nat.card a.F := by
  refine Nat.card_congr (Equiv.ofBijective (fun t : a.F =>
    (⟨t • x,t,rfl⟩ : {y // a.onLine x y})) ⟨?_,?_⟩).symm
  · intro s t e
    exact (smul_left_injective a.F h) (congrArg Subtype.val e)
  · rintro ⟨_,t,rfl⟩
    exact ⟨t,rfl⟩

theorem size : a.degree = Nat.card a.F ^ finrank a.F a.V := by
  let _ := Fintype.ofFinite a.F
  let _ := Fintype.ofEquiv _ (RegularOrder.number a.vectors).symm
  rw [Nat.card_eq_fintype_card,← Module.card_eq_pow_finrank]
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (RegularOrder.number a.vectors).symm)

end Space
end Local

end Node

end GI.LogSquared.FrameRAM
end
