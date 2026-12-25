module

public import Isomorphism.LogSquared.FrameRAM.CatalogFinish

@[expose] public section

/-! # Bounded iteration with a single generator list as the evolving state -/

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

namespace LocalSylow
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)


include hn in
theorem loop (v : ∀ i, ℕ → List (G i)) {m b : α → ℕ}
    (hm : Num Γ m) (hb : Num Γ b)
    (init : PermList Γ (fun i => (v i 0).map (u i)))
    (size : ∀ i j, j ≤ m i → (v i j).length ≤ b i)
    (advance : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (m (e i)), Num Δ (fun i => (j i).val) →
      PermList Δ (fun i => (v (e i) (j i).val).map (u (e i))) →
      PermList Δ (fun i => (v (e i) ((j i).val+1)).map (u (e i)))) :
    PermList Γ (fun i => (v i (m i)).map (u i)) := by
  let w := fun i j => (Codec.permutation (n i)).list.put ((v i j).map (u i))
  refine Word.iterateFin (v := w) init hm ?_ (Atom.Probe.space_num hn hb) ?_
  · let Δ := (Γ.bindFin m).adjoin (fun z => w z.1 z.2.val)
    have h : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
    have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ m).pull id some (fun _ _ => rfl)
    exact advance h Sigma.snd hj (Word.input Δ none)
  · intro i j hj
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact size i j hj

end LocalSylow

end GI.LogSquared.FrameRAM
end
