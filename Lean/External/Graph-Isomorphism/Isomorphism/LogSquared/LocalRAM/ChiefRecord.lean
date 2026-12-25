module

public import Isomorphism.LogSquared.LocalRAM.ChiefUnroll

@[expose] public section

/-! # A bit program for the variable-length factor tape -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Refinement

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.First.Affine.Chart.Seed
open GI.LogSquared.Wide.BuildChain GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B U : ∀ i, Level (v i))
    (hn : Num Γ (fun i => (v i).n))
    (hg : PermList Γ (fun i => (s i).map (v i).act))
    (hb : Given Γ v B) (hu : Given Γ v U)

open GI.RAM.Quartic.Aligned.Common
variable [∀ i, Finite (v i).G] {c : α → ℕ} (hc : Num Γ c)
    (bound : ∀ i, abelianOrder (v i).G ≤ c i)

include hn hg hb hc bound in
theorem emit_word : Word Γ (fun i => emit (v i) (s i) (hs i) (B i)) := by
  have ht := tick_word v s hs B hn hg hb hc bound
  apply Word.congr (Word.iteEq (full_test v s hs B hn hg hb) (Num.const _ 1)
    (Word.const _ []) ((Fields.frame_word hb).append (Fields.frame_word ht)))
  intro i
  by_cases h : ⊤ ≤ (B i).group <;> simp [bit_eq,emit,h,record,nodeCode]

include hn hg hb hc bound in
theorem run_word {k : α → ℕ} (hk : Num Γ k)
    (h : ∀ i, Nat.card (v i).G ≤ 2^(k i) * Nat.card (B i).group) :
    Word Γ (fun i => tape (v i).act
      (BuildChain.run (v i).D (s i) (hs i) (k i) (B i) (h i)).chain) := by
  let t := fun i j => (tick (v i) (s i) (hs i))^[j] (B i)
  have inc : Inclusion Γ Γ.bind Prod.fst := ⟨some,fun _ _ => rfl⟩
  have curr := at_time (Γ := Γ.bind) (fun z => v z.1) (fun z => s z.1) (fun z => hs z.1)
    (fun z => B z.1) (hn.weaken inc) (Word.weaken hg inc) (Word.weaken hb inc)
    (hc.weaken inc) (fun z => bound z.1) (Num.index Γ)
  have out := emit_word (Γ := Γ.bind) (fun z => v z.1) (fun z => s z.1) (fun z => hs z.1)
    (fun z => t z.1 z.2) (hn.weaken inc) (Word.weaken hg inc) curr
    (hc.weaken inc) (fun z => bound z.1)
  exact (Word.tabulate' hk out).congr fun i =>
    (run_tape (v i) (s i) (hs i) (B i) (k i) (h i)).symm

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
