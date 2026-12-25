module

public import GIE.Candidates.Base
public import GIE.Arrays.Index
public import GIE.Subsets.State

@[expose] public section

/-! # The single wire format used for candidates and faithful replies -/

noncomputable section
namespace GIE.Candidate

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}

abbrev Result (d : ℕ) := Option (GeneratorCoset (Maps d))
def record {d : ℕ} (r : Result d) := Solvable.reply (MonoidHom.id _) r

variable {r : ∀ i, Result (n i)} {z : ∀ i, GeneratorCoset (Maps (n i))}
  {a : ∀ i, Candidate (n i) (t i)} {c : ∀ i, Pool (n i) (t i)}

structure Known (Γ : Context α) {n : α → ℕ} (z : ∀ i, GeneratorCoset (Maps (n i))) : Prop where
  list : PermList Γ (fun i => (z i).generators)
  rep : Scan.Table Γ (fun i => (z i).rep)

theorem absent (h : Word Γ (fun i => record (r i))) : Truth Γ (fun i => r i = none) :=
  Solvable.absent (fun _ => MonoidHom.id _) r h

theorem empty_bit (h : Word Γ (fun i => word (c i))) : Truth Γ (fun i => c i = none) :=
  (absent (r := fun i => (c i).map Candidate.z) h).iff fun _ => Option.map_eq_none_iff

theorem read (hn : Num Γ n) (h : Word Γ (fun i => record (some (z i)))) : Known Γ z := by
  obtain ⟨a,b⟩ := Solvable.parts (fun i => MonoidHom.id (Maps (n i))) (fun i => some (z i)) hn h
  exact ⟨Word.congr a fun i => by simp [Solvable.generators],b⟩

theorem live (hn : Num Γ n) (h : Word Γ (fun i => word (some (a i)))) :
    Known Γ (fun i => (a i).z) := read (z := fun i => (a i).z) hn h

theorem write (h : Known Γ z) : Word Γ (fun i => record (some (z i))) := by
  apply ((Word.bit Γ true).append (Word.append h.list h.rep)).congr
  intro i
  simp [record,Solvable.reply,GeneratorCoset.project,GI.Faithful.Payload.cosetCodec,
    Codec.pair,Codec.option,Codec.via]

theorem compressed (hn : Num Γ n) (h : Known Γ (fun i => (a i).z)) :
    Word Γ (fun i => word (some (a i).compress)) :=
  write (z := fun i => (a i).compress.z) ⟨h.list.compressed hn,h.rep⟩

theorem cap {v t : ℕ} {p : Pool v t} (h : short p) : (word p).length ≤ (v+2)^5 := by
  apply Meet.tag_length
  apply Meet.projected_compact
  intro z e
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [sq]
  exact h b hb

end GIE.Candidate
