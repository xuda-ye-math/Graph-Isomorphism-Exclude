module

public import Isomorphism.LogSquared.RelativeRAM.Table.Exchange

@[expose] public section

/-! # Access to collected replies in their original order -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}

variable {n : α → ℕ} (v : ∀ i, Fin (n i) → (x i).Value)

theorem Arena.pull (h : Arena Γ x) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Arena Δ (fun i => x (e i)) :=
  ⟨h.degree.weaken inc,h.gens.weaken inc⟩

theorem after_rows (env : Arena Γ x) (data : Coordinates Γ x)
    (phy : Physical Γ (fun i => (x i).X)) (hn : Num Γ n)
    (hw : Word Γ (fun i => Focus.vector (x i).D.base (v i))) :
    Plays Γ (fun i => (x i).X.log ((x i).conjunction (List.ofFn (v i))))
      (fun i => (x i).result ((x i).conjunction (List.ofFn (v i)))) := by
  have raw : Word Γ (fun i => First.Listed.Merge.stream (x i).D.base (List.ofFn (v i))) := by
    apply hw.congr
    intro i
    simp only [Focus.vector,First.Listed.Merge.stream,Codec.vector,List.map_ofFn]
    rfl
  apply impose env (data.meets phy) _ (hn.congr fun i => List.length_ofFn.symm)
  intro β Δ e inc j hj
  exact (First.Listed.Merge.entry_word (env.degree.weaken inc) (raw.weaken inc) hj).congr
    (fun i => First.Listed.Merge.entry_eq (x (e i)).D.base (List.ofFn (v (e i))) (j i))

end GI.LogSquared.Wide.Wire.RelativeRun
end
