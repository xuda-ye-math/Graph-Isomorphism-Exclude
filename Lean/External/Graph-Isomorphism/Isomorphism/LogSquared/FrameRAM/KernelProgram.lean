module

public import Isomorphism.LogSquared.FrameRAM.KernelChain

@[expose] public section

/-! # Compute all small-index restrictions with a single compressed list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Subgroup

namespace SmallMeet
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)


variable {b : α → ℕ} (s : ∀ i, List (G i)) (hb : Num Γ b)
    (hs : PermList Γ (fun i => (s i).map (u i)))
open scoped _root_.Classical


variable {m : α → ℕ} (K : ∀ i, Fin (m i) → Subgroup (G i))

def Indexed (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (m (e i)), Num Δ (fun i => (j i).val) →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => u (e i) (g i)) →
      Num Δ (fun i => bit (g i ∈ K (e i) (j i)))

include hn faithful hb hs in
theorem run (hm : Num Γ m) (hk : ∀ i j, (K i j).index ≤ b i) (test : Indexed u K Γ) :
    PermList Γ (fun i => (chain (K i) (s i) (b i) (m i)).map (u i)) := by
  have count := Atom.Probe.count (l := s) (f := fun i => ⇑(u i)) hs
  apply LocalSylow.loop u hn (fun i => chain (K i) (s i) (b i)) hm
    (count.add (hn.mul hn)) hs (fun i j _ => space _ _ _ _ (faithful i) j)
  intro β Δ e inc j hj old
  have test' : RowScan.Test (fun i => u (e i)) (fun i => K (e i) (j i)) Δ := by
    intro γ Ω f z
    exact test (e := e ∘ f) ⟨z.port ∘ inc.port,fun k i =>
      (z.value (inc.port k) i).trans (inc.value k (f i))⟩ (fun i => j (f i)) (hj.weaken z)
  apply Word.congr (compute (fun i => u (e i)) (fun i => faithful (e i))
    (hn.weaken inc) (fun i => chain (K (e i)) (s (e i)) (b (e i)) (j i).val)
    (hb.weaken inc) old _ (fun i => hk (e i) (j i)) test')
  intro i
  simp only [next]

end SmallMeet

end GI.LogSquared.FrameRAM
end
