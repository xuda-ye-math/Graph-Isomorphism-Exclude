module

public import Isomorphism.LogSquared.ExplicitRAM.Columns
public import GIMachine.First.Restrict.Assemble

@[expose] public section

/-!
# Matrix access and reconstruction for every explicit request

A cell routine can work on any reindexing of the context. Apply it
to the two finite indices, then write all row and column headers.
This also writes the correct header for the empty matrix.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}


variable {u : ∀ i, Fin (n i) → Fin (n i) → Reply (c i)}

theorem Given.extend (h : Given Γ c) {Δ : Context β} (f : β → α) (k : Γ.Key → Δ.Key)
    (hk : ∀ i x, Δ.val (k i) x = Γ.val i (f x)) : Given Δ (fun i => c (f i)) :=
  ⟨h.degree.pull f k hk,Word.pull h.gens f k hk,Word.pull h.relations f k hk⟩

def Cells (Γ : Context α) {v n : α → ℕ} (c : ∀ i, Cover (Fin (v i)))
    (u : ∀ i, Fin (n i) → Fin (n i) → Reply (c i)) : Prop :=
  ∀ {β : Type} {Δ : Context β} (f : β → α) (k : Γ.Key → Δ.Key),
    (∀ i x, Δ.val (k i) x = Γ.val i (f x)) → ∀ (r s : ∀ b, Fin (n (f b))),
    Num Δ (fun b => (r b).val) → Num Δ (fun b => (s b).val) →
    Word Δ (fun b => output (c (f b)) (u (f b) (r b) (s b)))

theorem Cells.read (hv : Num Γ v) (hn : Num Γ n)
    (hw : Word Γ (fun i => (Tables.Packet.matrixCodec (v i) (n i)).put
      (fun r s => ambient (c i) (u i r s)))) : Cells Γ c u := by
  intro β Δ f k hk r s hr hs
  apply (Restrict.cell_word (hv.pull f k hk) (hn.pull f k hk) (hw.pull f k hk) hr hs).congr
  intro b
  exact Restrict.cell_eq ⟨v (f b),n (f b),[],fun a z => ambient (c (f b)) (u (f b) a z)⟩
    (r b) (s b)

theorem Cells.write (h : Cells Γ c u) (hn : Num Γ n) :
    Word Γ (fun i => (Tables.Packet.matrixCodec (v i) (n i)).put
      (fun r s => ambient (c i) (u i r s))) := by
  apply Restrict.vector_word (c := fun i => (Payload.cosetCodec (v i)).option.vector (n i))
    (f := fun i r s => ambient (c i) (u i r s)) hn
  let l := fun z : Σ i, Fin (n i) => n z.1
  apply Restrict.vector_word (c := fun z => (Payload.cosetCodec (v z.1)).option)
    (f := fun z s => ambient (c z.1) (u z.1 z.2 s)) (hn.liftFin n)
  exact h (Δ := (Γ.bindFin n).bindFin l) (fun z : Σ t, Fin (l t) => z.1.1)
    (fun i => some (some i)) (fun _ _ => rfl) (fun z => z.1.2) (fun z => z.2)
    ((Num.finIndex Γ n).liftFin l) (Num.finIndex (Γ.bindFin n) l)

theorem Cells.closeAll (h : Cells Γ c u) (g : Given Γ c) :
    Cells Γ c (fun i r s => close (c i) (u i r s)) := by
  intro β Δ f k hk r s hr hs
  exact (g.extend f k hk).closeCell (h f k hk r s hr hs)

end GI.LogSquared.Explicit.Wire
end
