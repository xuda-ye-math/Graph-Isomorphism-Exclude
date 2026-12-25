module

public import Isomorphism.LogSquared.FrameRAM.PassPath
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-! # Run a bounded loop whose output certificate changes at each index -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula

variable {α : Type} {Γ : Formula.Context α}

namespace BoundedPass
variable {N B : α → ℕ} {S : α → ℕ → Type}
    (put : ∀ i j, S i j → Bits) (start : ∀ i, S i 0)
    (step : ∀ i (j : Fin (N i)), S i j.val → S i (j.val+1))

def Law (Γ : Context α) (N : α → ℕ) (put : ∀ i j, S i j → Bits)
    (step : ∀ i (j : Fin (N i)), S i j.val → S i (j.val+1)) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ i, Fin (N (e i))) (q : ∀ i, S (e i) (j i).val),
      Num Δ (fun i => (j i).val) → Word Δ (fun i => put (e i) (j i).val (q i)) →
        Word Δ (fun i => put (e i) ((j i).val+1) (step (e i) (j i) (q i)))

theorem run (hn : Num Γ N) (hi : Word Γ (fun i => put i 0 (start i)))
    (hb : Num Γ B) (small : ∀ i j (q : S i j), (put i j q).length ≤ B i)
    (law : Law Γ N put step) :
    Word Γ (fun i => put i (N i) (path start step i (N i) le_rfl)) := by
  let w := tape put start step
  have init : Word Γ (fun i => w i 0) := hi.congr fun i => (read put start step i 0 (Nat.zero_le _)).symm
  suffices Word Γ (fun i => w i (N i)) from
    this.congr fun i => read put start step i (N i) le_rfl
  refine Word.iterateFin (v := w) init hn ?_ hb ?_
  · let Δ := (Γ.bindFin N).adjoin (fun z => w z.1 z.2.val)
    have inc : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
    have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ N).pull id some (fun _ _ => rfl)
    have t := law inc Sigma.snd (fun z => path start step z.1 z.2.val z.2.isLt.le) hj
      ((Word.input Δ none).congr fun z => read put start step z.1 z.2.val z.2.isLt.le)
    exact t.congr fun z => (advance put start step z.1 z.2).symm
  · intro i j hj
    rw [show w i j = _ from read put start step i j hj]
    exact small i j _

end BoundedPass

end GI.LogSquared.FrameRAM
end
