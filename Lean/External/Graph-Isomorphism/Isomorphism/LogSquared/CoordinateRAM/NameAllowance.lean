module

public import GITheory.Bound.Enumeration.Local
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-! # The order of the scan is independent of the valid upper bound -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches
open GI.Tables.Bounded

section
variable {G : Type} [Group G] [Finite G] (K : Subgroup G)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ K)
    (s : List G) (hs : GI.listGroup s = ⊤)

include hs

private theorem found {m : ℕ} (hm : K.index ≤ m) :
    let _ := cosetEq K test ok
    representatives (cosets K) (QuotientGroup.mk 1) s m = some (tails K test ok s m) := by
  let _ := cosetEq K test ok
  obtain ⟨r,hr,_⟩ := (tails_spec K test ok s m hs hm).2 1
  unfold GI.Position.Batches.tails at hr ⊢
  dsimp only
  cases e : representatives (cosets K) (QuotientGroup.mk 1) s m with
  | none => simp [e] at hr
  | some l => rfl

theorem sameScan {m n : ℕ} (hm : K.index ≤ m) (hn : K.index ≤ n) :
    tails K test ok s m = tails K test ok s n ∧
    smallGenerators K test ok s m = smallGenerators K test ok s n := by
  let _ := cosetEq K test ok
  have e := representatives_unique (found K test ok s hs hm) (found K test ok s hs hn)
  exact ⟨e,congrArg (GI.Sift.schreierList (cosets K) (QuotientGroup.mk 1) s) e⟩

end


end GI.LogSquared.Wide.Wire.CoordinatePlay
end
