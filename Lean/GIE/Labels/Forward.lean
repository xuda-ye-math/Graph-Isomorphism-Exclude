module

public import GIE.Labels.Reply

@[expose] public section

/-! # Returning to point maps before pasting pieces -/

namespace GIE.Labels

open GI

variable {b : ℕ}

def forward (q : Key b) : Set (Map b) := {u | u⁻¹ ∈ q.2}

theorem forward_key (x : Row b) :
    forward x.key = {u | ∃ θ ∈ listGroup x.generators, u = (x.rep)⁻¹ * θ⁻¹} := by
  ext u
  change u⁻¹ * x.rep⁻¹ ∈ listGroup x.generators ↔ _
  constructor
  · intro h
    exact ⟨_,h,by simp [← mul_assoc]⟩
  · rintro ⟨θ,h,rfl⟩
    simpa using h

theorem forward_move (q : Key b) (f : Map b) :
    forward (move q f) = (fun u => f⁻¹ * u) '' forward q := by
  ext u
  change u⁻¹ * f⁻¹ ∈ q.2 ↔ ∃ v, v⁻¹ ∈ q.2 ∧ f⁻¹ * v = u
  constructor
  · intro h
    exact ⟨f * u, by rwa [mul_inv_rev], inv_mul_cancel_left ..⟩
  · rintro ⟨v,h,rfl⟩
    simpa using h

def Sends (X Y : List (Row b)) (f : Map b) : Prop := Matches X Y f⁻¹

theorem decode_witness {X Y : List (Row b)} {z : FullReply b} (h : Correct X Y z)
    {f : Map b} (hf : z.1 = some f) :
    Sends X Y f⁻¹ ∧ ∀ g, Sends X Y g ↔
      (∃ σ ∈ listGroup z.2.1, g = f⁻¹ * σ) ∧
      (∃ τ ∈ listGroup z.2.2, g = τ * f⁻¹) := by
  refine ⟨by simpa [Sends] using h.1 f hf, fun g => ?_⟩
  obtain ⟨left,right⟩ := h.full hf
  change g⁻¹ ∈ {u | Matches X Y u} ↔ _
  constructor
  · intro hg
    have hl := hg
    rw [left,mem_rightSet] at hl
    rw [right] at hg
    change f⁻¹ * g⁻¹ ∈ listGroup z.2.2 at hg
    exact ⟨⟨_,(listGroup z.2.1).inv_mem hl,by simp [← mul_assoc]⟩,
           ⟨_,(listGroup z.2.2).inv_mem hg,by simp⟩⟩
  · rintro ⟨⟨σ,hσ,rfl⟩,_⟩
    rw [left,mem_rightSet]
    simpa using (listGroup z.2.1).inv_mem hσ

theorem forward_self {X : List (Row b)} {s : List (Map b)} (h : Generates X s) (f : Map b) :
    f ∈ listGroup s ↔ Sends X X f := by
  rw [h.2]
  exact (aut X).inv_mem_iff.symm

theorem distinct_orders {r s : ℕ} (h : r ≠ s) : IsEmpty (Fin r ≃ Fin s) :=
  ⟨fun e => h (by simpa using Fintype.card_congr e)⟩

theorem forward_cycle :
    let f := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
    f⁻¹ 0 = 2 ∧ f 0 = 1 := by decide

end GIE.Labels
