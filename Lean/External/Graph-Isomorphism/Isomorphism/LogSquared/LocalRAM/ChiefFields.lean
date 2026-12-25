module

public import Isomorphism.LogSquared.LocalRAM.ChiefImage

@[expose] public section

/-! # Recovering the exact number of fields without a length oracle -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.RAM.Quartic.Aligned.Common
open Refinement GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α}

namespace Endpoints

theorem field_bound (l : List Bits) : l.length ≤ (fields l).length := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    change l.length + 1 ≤ (Driver.frame b ++ fields l).length
    rw [Driver.frame_word,List.length_append,List.length_append,Codec.nat_length]
    omega

theorem field_count (l : List Bits) (n : ℕ) (h : l.length ≤ n) :
    (∑ j ∈ Finset.range n, if (Fields.walk (fields l) j).length = 0 then 0 else 1) =
      l.length := by
  have e (j : ℕ) : (Fields.walk (fields l) j).length = 0 ↔ l.length ≤ j := by
    rw [Fields.walk_fields]
    constructor
    · have := field_bound (l.drop j)
      rw [List.length_drop] at this
      omega
    · intro hj
      rw [List.drop_eq_nil_of_le hj]
      rfl
  simp only [e]
  induction n, h using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl (g := fun _ => 1)
      (fun j hj => ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)))]
    simp
  | succ n h ih => rw [Finset.sum_range_succ,ih,ite_eq_left h,Nat.add_zero]

theorem count {l : α → List Bits} (h : Word Γ (fun i => fields (l i))) :
    Num Γ (fun i => (l i).length) := by
  have walk : Word Γ.bind (fun z => Fields.walk (fields (l z.1)) z.2) := by
    refine Word.iterate (v := fun z j => Fields.walk (fields (l z.1)) j)
      h.lift (Num.index Γ) ?_ h.lift.length (fun _ _ _ => Fields.walk_bound _ _)
    let Δ := (Γ.bind.reindex (@Prod.fst (α × ℕ) ℕ)).adjoin
      (fun z => Fields.walk (fields (l z.1.1)) z.2)
    exact Fields.skip_word (Word.input Δ none)
  exact (Num.sum' h.length (walk.length.iteEq (Num.const _ 0) (Num.const _ 0)
    (Num.const _ 1))).congr fun i => field_count (l i) _ (field_bound _)

end Endpoints

end GI.LogSquared.Wide.Wire.TablesRun
end
