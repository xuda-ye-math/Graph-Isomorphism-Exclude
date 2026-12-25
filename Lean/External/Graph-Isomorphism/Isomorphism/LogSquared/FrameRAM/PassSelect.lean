module

public import Isomorphism.LogSquared.FrameRAM.PassRun

@[expose] public section

/-! # Retain a certificate for the precise transition selected by the shared program -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula

variable {α : Type} {Γ : Formula.Context α}

namespace BoundedPass
variable {N B : α → ℕ} {S : α → ℕ → Type}
    (put : ∀ i j, S i j → Bits) (start : ∀ i, S i 0)
    (step : ∀ i (j : Fin (N i)), S i j.val → S i (j.val+1))

universe u

theorem select (R : ∀ i (j : Fin (N i)), S i j.val → Type u)
    (take : ∀ i (j : Fin (N i)) (q : S i j.val), R i j q → S i (j.val+1))
    (h : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ i, Fin (N (e i))) (q : ∀ i, S (e i) (j i).val),
      Num Δ (fun i => (j i).val) → Word Δ (fun i => put (e i) (j i).val (q i)) →
        ∃ r : ∀ i, R (e i) (j i) (q i),
          Word Δ (fun i => put (e i) ((j i).val+1) (take (e i) (j i) (q i) (r i)))) :
    ∃ f : ∀ i (j : Fin (N i)) (q : S i j.val), R i j q,
      Law Γ N put (fun i j q => take i j q (f i j q)) := by
  let T := Σ z : Σ i, Fin (N i), S z.1 z.2.val
  let π := fun x : T => x.1
  let w := fun x : T => put x.1.1 x.1.2.val x.2
  let E := ((Γ.bindFin N).reindex π).adjoin w
  have inc : Inclusion Γ E (fun x => x.1.1) := ⟨fun i => some (some i),fun _ _ => rfl⟩
  have idx : Num E (fun x => x.1.2.val) := (Num.finIndex Γ N).pull π some (fun _ _ => rfl)
  obtain ⟨r,hr⟩ := h inc (fun x => x.1.2) (fun x => x.2) idx (Word.input E none)
  refine ⟨fun i j q => r ⟨⟨i,j⟩,q⟩,?_⟩
  intro β Δ e a j q hj hq
  let z := fun i => ones ((j i).val+1)
  let v := fun i => put (e i) (j i).val (q i)
  apply (hj.add (Num.const _ 1)).ones.letWord
  apply (show Word (Δ.adjoin z) v from hq.pull id some (fun _ _ => rfl)).letWord
  apply hr.pull (Δ := (Δ.adjoin z).adjoin v)
    (fun i => ⟨⟨e i,j i⟩,q i⟩) (Option.map (Option.map a.port))
  rintro (_ | (_ | k)) i
  · rfl
  · rfl
  · exact a.value k i

end BoundedPass

end GI.LogSquared.FrameRAM
end
