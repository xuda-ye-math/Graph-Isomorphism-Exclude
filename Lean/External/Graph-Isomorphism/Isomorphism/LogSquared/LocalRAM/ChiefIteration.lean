module

public import Isomorphism.LogSquared.LocalRAM.ChiefOrbit

@[expose] public section

/-! # Random access to each state of the padded chief construction -/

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

variable [∀ i, Finite (v i).G] {c : α → ℕ} (hc : Num Γ c)
    (bound : ∀ i, abelianOrder (v i).G ≤ c i)

include hn hg hb hc bound in
theorem at_time {k : α → ℕ} (hk : Num Γ k) :
    Given Γ v (fun i => (tick (v i) (s i) (hs i))^[k i] (B i)) := by
  let t := fun i j => (tick (v i) (s i) (hs i))^[j] (B i)
  let w := fun i j => (Codec.permutation (v i).n).list.put ((t i j).gens.map (v i).act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have now : Given Δ (fun z => v z.1) (fun z => t z.1 z.2) := Word.input Δ none
  have next := tick_word (Γ := Δ) (fun z => v z.1) (fun z => s z.1) (fun z => hs z.1)
    (fun z => t z.1 z.2) (hn.weaken inc) (Word.weaken hg inc) now
    (hc.weaken inc) (fun z => bound z.1)
  have sq := (hn.mul hn).congr (fun i => (pow_two (v i).n).symm)
  refine Word.iterate (v := w) hb hk ?_ (Atom.Probe.space_num hn sq) ?_
  · apply Word.congr next
    intro z
    simp only [w,t,Function.iterate_succ_apply']
  intro i j _
  apply Atom.Probe.list_size
  rw [List.length_map,← (v i).size]
  exact (t i j).short

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
