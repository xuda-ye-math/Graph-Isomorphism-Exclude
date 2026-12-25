module

public import GIMachine.First.Quartic.TerminalLifts.Search
public import GIMachine.First.Adjusted.Read
public import GIMachine.First.Adjusted.Columns
public import GIMachine.First.Listed.Packer

@[expose] public section

/-!
# Obtaining the listed source packet from an alignment

The compressed Schreier columns carry the two synchronized actions
needed to enumerate the local image. Prefixing all retained columns
to the original alignment produces a listed source packet.
-/

namespace GI.RAM.First.Quartic.TerminalLifts

open GI.Tables GI.Faithful Formula

theorem prepend {α : Type} {Γ : Context α} {B : α → Type} [∀ i, Group (B i)]
    {s q W : α → ℕ} (v : ∀ i, Blocks.Raw (s i) (q i))
    (ρ : ∀ i, RightAction (B i) (Fin (q i))) (φ : ∀ i, B i →* Perm (s i))
    (g : ∀ i, List (B i)) (hg : ∀ i, listGroup (g i) = ⊤)
    (red : ∀ i, Adjusted.Reduction (v i).stabilizers ((g i).map ((φ i).prod (ρ i).toPerm)))
    (hw : Num Γ W)
    (bound : ∀ i, (Tables.Image.all (ρ i) (g i) (hg i)).length ≤ W i)
    (h : Word Γ (fun i => (v i).encode)) :
    Num Γ (fun i => (Tables.Image.all (ρ i) (g i) (hg i)).length) ∧
    Word Γ (fun i => (Packet.columnCodec (s i) (q i)).list.put
      ((Tables.Image.all (ρ i) (g i) (hg i)).map ((φ i).prod (ρ i).toPerm)) ++ (v i).encode) := by
  have he : Word Γ (fun i => (v i).encode ++ []) := h.congr fun _ => (List.append_nil _).symm
  have reduced := Adjusted.reduced_word red (Adjusted.header_word he)
  have columns := all_word ρ φ g hg bound (Adjusted.degree_num he) (Adjusted.arity_num he) hw reduced
  exact ⟨columns.count.congr (fun _ => List.length_map _),Word.append columns h⟩

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
    {s n m d W : α → ℕ} {ρ : ∀ i, RightAction (G i) (Fin (n i))}
    {σ : ∀ i, RightAction (G i) (Fin (m i))}
    (R : ∀ i, Numbered (d i) (s i) (G i)) (P : ∀ i, Layer (ρ i) (σ i))
    (a : ∀ i, Fin (m i)) (c : ∀ i, Cells (G i) (n i)) (u : ∀ i, G i)

def lifts (i : α) :=
  let b := (Fixed.Scope.stabilizer (R i) (σ i) (a i)).base
  Tables.Image.all ((P i).children (a i)).action b.gens b.generated

theorem source_word (hw : Num Γ W) (bound : ∀ i, (lifts R P a i).length ≤ W i)
    (h : Word Γ (fun i => (Blocks.raw (R i) (P i) (a i) (c i) (u i)).encode)) :
    Num Γ (fun i => (lifts R P a i).length) ∧
      Word Γ (fun i => Listed.source (R i) (P i) (a i) (c i) (u i) (lifts R P a i)) := by
  let v := fun i => Blocks.raw (R i) (P i) (a i) (c i) (u i)
  let b := fun i => Fixed.Scope.stabilizer (R i) (σ i) (a i)
  let act := fun i => ((P i).children (a i)).action
  exact prepend v act (fun i => (b i).base.action) (fun i => (b i).base.gens)
    (fun i => (b i).base.generated) (fun i => Adjusted.of_scope (b i) (act i)) hw bound h

end GI.RAM.First.Quartic.TerminalLifts
