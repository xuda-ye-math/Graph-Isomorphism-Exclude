module

public import GIReduce.LogSquared.Positions.BlockArrows

@[expose] public section

/-!
# Deduplicating center arrows from a quotient scan
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy
variable {F H I : Type} [Field F] [Group H]
variable (D : Centers F H I) (i j : I)

variable [DecidableEq I] [DecidableEq (Iso D i j)] (s : List H)

def readArrow (g : H) : Option (Iso D i j) :=
  if h : D.W.act i g = j then some (D.arrow i j g h) else none

def choices := (s.filterMap (readArrow D i j)).dedup

omit [DecidableEq (Iso D i j)] in
theorem read_eq (g : H) (a : Iso D i j) :
    readArrow D i j g = some a ↔ ∃ h : D.W.act i g = j, D.arrow i j g h = a := by
  unfold readArrow
  split <;> simp_all

theorem choices_iff (a : Iso D i j) :
    a ∈ choices D i j s ↔ ∃ g ∈ s, ∃ h : D.W.act i g = j, D.arrow i j g h = a := by
  simp only [choices,List.mem_dedup,List.mem_filterMap,read_eq]

theorem choices_spec (hs : ∀ g, g ∈ s) (a : Iso D i j) :
    a ∈ choices D i j s ↔ available D i j a := by
  simp only [choices_iff,available,hs,true_and]

theorem choices_bound {b : ℕ} (hb : Periods H b) : (choices D i j s).length ≤ b := by
  have hn : (choices D i j s).Nodup := List.nodup_dedup _
  have hf : ∀ a ∈ choices D i j s, available D i j a := by
    intro a ha
    obtain ⟨g,_,hg⟩ := (choices_iff D i j s a).mp ha
    exact ⟨g,hg⟩
  cases hl : choices D i j s with
  | nil => exact Nat.zero_le _
  | cons t l =>
    have ht := hf t (by rw [hl]; exact List.mem_cons_self)
    let f : {a // a ∈ choices D i j s} → (stabilizerMap D i).range :=
      fun a => ⟨a.val.trans t.symm,relative D (hf _ a.property) ht⟩
    have hi : Function.Injective f := by
      intro a c hac
      apply Subtype.ext
      ext x
      exact t.symm.injective (DFunLike.congr_fun (congrArg Subtype.val hac) x)
    have he := ((List.nodup_attach.mpr hn).map hi).length_le_natCard
    rw [List.length_map,List.length_attach,hl] at he
    exact he.trans (cyclic_size D i hb)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

