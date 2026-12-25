module

public import GIMachine.First.Atom.Lift.Result
public import GIMachine.First.Restrict.Assemble
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# Assembling a table from its visible action and cells

The paired columns use the same generator index on both sides.
Row and column indices range independently over the numbered row set.
This lemma imposes no promise on the contents of the cells.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.TablePacket

open Formula Image GI.Faithful

def display {m : ℕ} {G : Type} [Group G] (u : G →* Perm m)
    (s : List G) (t : Tables.Input G) : Tables.Packet where
  degree := m
  rows := t.rows
  body := (s.map (u.prod t.action.toPerm),
    fun i j => (t.cell i j).map (GeneratorCoset.project u))

variable {α : Type} {Γ : Context α} {m : α → ℕ} {G : α → Type} [∀ a, Group (G a)]
    (u : ∀ a, G a →* Perm (m a)) (s : ∀ a, List (G a)) (t : ∀ a, Tables.Input (G a))

theorem columns (hm : Num Γ m) (hn : Num Γ (fun a => (t a).rows))
    (hg : PermList Γ (fun a => (s a).map (u a)))
    (hr : PermList Γ (fun a => (s a).map (t a).action.toPerm)) :
    Scan.Batch Γ (fun a => (display (u a) (s a) (t a)).body.1) := by
  apply Atom.Lift.pack hm hn
  · apply Word.congr hg
    intro a
    simp only [display,List.map_map]
    rfl
  · apply Word.congr hr
    intro a
    simp only [display,List.map_map]
    rfl

theorem assemble (hm : Num Γ m) (hn : Num Γ (fun a => (t a).rows))
    (hg : PermList Γ (fun a => (s a).map (u a)))
    (hr : PermList Γ (fun a => (s a).map (t a).action.toPerm))
    (hc : ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ i b, Δ.val (r i) b = Γ.val i (e b)) →
      ∀ i j : ∀ b, Fin (t (e b)).rows, Num Δ (fun b => (i b).val) →
        Num Δ (fun b => (j b).val) →
        Word Δ (fun b => Solvable.reply (u (e b)) ((t (e b)).cell (i b) (j b)))) :
    Word Γ (fun a => (display (u a) (s a) (t a)).encode) := by
  let n := fun a => (t a).rows
  let k := fun z : Σ a, Fin (n a) => n z.1
  let w := fun a => (Payload.cosetCodec (m a)).option
  let cells := fun a => (display (u a) (s a) (t a)).body.2
  have hd : Word Γ (fun a => (Tables.Packet.matrixCodec (m a) (n a)).put (cells a)) := by
    apply Restrict.vector_word (c := fun a => (w a).vector (n a)) (f := cells) hn
    apply Restrict.vector_word (c := fun z => w z.1)
      (f := fun z => cells z.1 z.2) (hn.liftFin n)
    exact hc ((Γ.bindFin n).bindFin k) (fun z => z.1.1) (fun i => some (some i))
      (fun _ _ => rfl) (fun z => z.1.2) Sigma.snd
      ((Num.finIndex Γ n).liftFin k) (Num.finIndex (Γ.bindFin n) k)
  exact hm.put.append (hn.put.append (Word.append (columns u s t hm hn hg hr) hd))

end GI.RAM.First.Quartic.Inflation.TablePacket
