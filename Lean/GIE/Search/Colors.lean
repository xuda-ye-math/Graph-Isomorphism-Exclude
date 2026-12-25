module

public import GIE.Tables.Decide

@[expose] public section

/-! # Prescribed images never change the decomposition threshold -/

noncomputable section
namespace GIE.Search

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Arrays GIE.Machine

variable {n b t k : ℕ}

variable (G : SimpleGraph (Fin n)) (f g : Fin n → Bits)

theorem layer_color (s : Layer n) :
    Layer.descend ⟨G,f⟩ b t k s = Layer.descend ⟨G,g⟩ b t k s := by
  rfl

theorem area_color (a : Area n) :
    Small b t k (a.draw ⟨G,f⟩) ↔ Small b t k (a.draw ⟨G,g⟩) := by
  exact ⟨fun h => ⟨h.mark,h.rim,h.eligible⟩,fun h => ⟨h.mark,h.rim,h.eligible⟩⟩

theorem pass_color :
    (Ink.mk G f).Pass b t k ↔ (Ink.mk G g).Pass b t k := by
  have e : (Ink.mk G f).tree b t k = (Ink.mk G g).tree b t k := by
    unfold Ink.tree
    rw [funext (layer_color (b := b) (t := t) (k := k) G f g)]
  unfold Ink.Pass Ink.piece
  rw [e]
  exact and_congr_left' (forall_congr' fun _ => forall_congr' fun _ => area_color G f g _)

end GIE.Search
