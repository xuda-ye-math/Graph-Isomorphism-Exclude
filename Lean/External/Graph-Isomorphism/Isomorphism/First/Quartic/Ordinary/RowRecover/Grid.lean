module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Tests
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Packet
public import GIReduce.Bound.Ordinary.Linked.Price

@[expose] public section

/-!
# Access to the collected and projected matrices

The cover matrix is clipped before top projection. Every projected
entry uses the same shortening as the compatibility test. The packet
sent to a local table reduction contains the numbered top generators,
the row permutations and this projected matrix.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {R : ∀ a, Numbered (d a) (m a) (G a)}
    {M : ∀ a, Fin (k a) → Fin (k a) → Answer (G a)}

structure Grid (Γ : Context α) (R : ∀ a, Numbered (d a) (m a) (G a))
    (M : ∀ a, Fin (k a) → Fin (k a) → Answer (G a)) : Prop where
  degree : Num Γ m
  count : Num Γ k
  encoded : Word Γ (fun a => grid (R a) (M a))

namespace Grid

variable (w : Grid Γ R M)
include w

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ k b, Δ.val (r k) b = Γ.val k (e b)) :
    Grid Δ (fun b => R (e b)) (fun b => M (e b)) :=
  ⟨w.degree.pull e r he,w.count.pull e r he,w.encoded.pull e r he⟩

theorem liftFin (l : α → ℕ) :
    Grid (Γ.bindFin l) (fun a => R a.1) (fun a => M a.1) :=
  w.pull Sigma.fst some (fun _ _ => rfl)

theorem cell (i j : ∀ a, Fin (k a)) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => QuarticJoined.reply (R a) (M a (i a) (j a))) :=
  grid_cell w.degree w.count w.encoded i j hi hj

theorem clipped : Grid Γ R (fun a => Input.clipped (M a) (m a)) := by
  let n := fun z : Σ a, Fin (k a) => k z.1
  have h := (w.liftFin k).liftFin n
  have hi := (Num.finIndex Γ k).liftFin n
  have hj := Num.finIndex (Γ.bindFin k) n
  refine ⟨w.degree,w.count,grid_word w.count ?_⟩
  exact clip _ h.degree (h.cell (fun z => z.1.2) Sigma.snd hi hj)

end Grid

namespace Data

variable {t : ∀ a, Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t) (hw : Word Γ (fun a => matrix (t a) (M a)))
include h hw

theorem cells : Grid Γ (fun a => (t a).coverNumbered) M :=
  ⟨h.degree,h.rowCount,hw⟩

theorem projection : Grid Γ (fun a => (t a).numbered) (fun a => (t a).project (M a)) := by
  let v := fun z : Σ a, Fin (k a) => k z.1
  have hw' := ((h.cells hw).liftFin k).liftFin v
  have hi := (Num.finIndex Γ k).liftFin v
  have hj := Num.finIndex (Γ.bindFin k) v
  refine ⟨h.topDegree,h.rowCount,grid_word h.rowCount ?_⟩
  exact ((h.liftFin k).liftFin v).projected _
    (hw'.cell (fun z => z.1.2) Sigma.snd hi hj)

theorem packet (hp : ∀ a, (t a).passes (M a) = true) :
    Word Γ (fun a => (((t a).table (M a) (hp a)).packet (t a).numbered).encode) := by
  apply TablePacket.assemble (fun a => (t a).numbered.action) (fun a => (t a).numbered.gens)
    (fun a => (t a).table (M a) (hp a)) h.topDegree h.rowCount h.numbered h.rows
  intro β Δ e r he i j hi hj
  exact ((h.projection hw).pull e r he).cell i j hi hj

end Data
end GI.RAM.Quartic.Focus

