module

public import Isomorphism.LogSquared.MatchRAM.Half

@[expose] public section

/-! # Dispatch on the two marker bits and read the quadratic payload -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay

variable {u : α → Format} {m : α → ℕ}
  {t : ∀ i, Tag (u i).K (m i)}

def payload {b : Format} {k : ℕ} : Tag b.K k → Matrix (Fin k) (Fin k) b.K
  | .quad A => A
  | _ => 1

theorem grid_payload (s : Space Γ u m) (h : Word Γ (fun i => (u i).marker (t i))) :
    Grid Γ u m (fun i => payload (t i)) := by
  have k := h.drop (Num.const Γ 1)
  have d := h.drop (Num.const Γ 2)
  have e : Word Γ (fun i => (u i).matrix (k := m i) 1) := s.identity
  apply (h.iteTop (k.iteTop d e) e).congr
  intro i
  dsimp only
  cases t i <;> rfl

theorem tag_cases (h : Word Γ (fun i => (u i).marker (t i)))
    (f : ∀ i, Tag (u i).K (m i) → Bits)
    (hl : Word Γ (fun i => f i .sl))
    (hp : Word Γ (fun i => f i .sp))
    (hu : Word Γ (fun i => f i .su))
    (hq : Word Γ (fun i => f i (.quad (payload (t i))))) :
    Word Γ (fun i => f i (t i)) := by
  have k := h.drop (Num.const Γ 1)
  apply (h.iteTop (k.iteTop hq hu) (k.iteTop hp hl)).congr
  intro i
  cases t i <;> rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
