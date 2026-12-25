module

public import Isomorphism.First.Alternative.Kernel.Bounds

@[expose] public section

/-!
# Endpoint programs on the actual register layout

Read the original payload in register 0 and the owner key in register
20. Register 21 holds the intermediate result. The two inputs and the
caller's memory are preserved by both programs.
-/

noncomputable section
namespace GI.RAM.FrameTable.Kernel

open GI.Faithful Formula

def encoded {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) :=
  Codec.nat.put t.m ++ (Codec.nat.put (t.m+x.degree) ++ Promotion.list (extended t))

def localList {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) :=
  Codec.nat.put x.degree ++ Promotion.list (stripped t)

structure Format (k : ℕ) where
  load : Program
  trim : Program
  left : ℕ → ℕ
  right : ℕ → ℕ
  left_poly : Poly left
  right_poly : Poly right
  load_run : ∀ {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)
    (s : State), s.reg 0 = x.payload.encode → s.reg 20 = Promotion.key t.cell →
    s.reg 21 = [] → Promotion.Spare k s →
    RunsTo load s (s.set 21 (encoded t)) (left x.degree)
  trim_run : ∀ {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)
    (s : State), s.reg 20 = Promotion.key t.cell → Promotion.Spare k s →
    RunsTo trim (s.set 21 (Promotion.list (fixed t))) (s.set 21 (localList t)) (right x.degree)

theorem format_exists (k : ℕ) : Nonempty (Format k) := by
  let r := fun b : Bool => if b then 20 else 0
  obtain ⟨a,u,hu,ra⟩ := request_word.assign r (dst := 21) (base := 26+k)
    (by intro i; unfold r; split <;> omega) (by omega)
  obtain ⟨b,v,hv,rb⟩ := output_word.assign₂ (dst := 21) (table := 20) (base := 26+k)
    (by omega) (by omega)
  refine ⟨⟨a,b,_,_,hu.comp volume_poly,hv.comp volume_poly,?_,?_⟩⟩
  · intro d x p t s h₀ h₂₀ h₂₁ hh
    have h := ra s (x.payload.encode,Promotion.key t.cell) (volume x.degree)
      (by rintro (_ | _); exact h₀; exact h₂₀)
      (by rintro (_ | _); exact payload_size x; exact key_size t)
      (by rw [h₂₁]; exact Nat.zero_le _) hh
    dsimp only at h
    rw [request_eq] at h
    exact h
  · intro d x p t s h₂₀ hh
    have h := rb (s.set 21 (Promotion.list (fixed t))) (volume x.degree)
      (by rw [State.set_here]; exact fixed_size t)
      (by rw [State.set_other _ (show 20 ≠ 21 by decide),h₂₀]; exact key_size t)
      (hh.set (by decide) _)
    dsimp only at h
    rw [State.set_here,State.set_other _ (show 20 ≠ 21 by decide),h₂₀,output_eq,State.set_set] at h
    exact h

def format (k : ℕ) : Format k := Classical.choice (format_exists k)

end GI.RAM.FrameTable.Kernel
