module

public import GIE.Boundary.Project
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-! # The union of trials is merged only after proving ternary closure -/

noncomputable section
namespace GIE.Boundary

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Occurrences GIE.Pasting GIE.Closure

def Short {d : ℕ} (a : Candidate.Result d) := ∀ z, a = some z → z.generators.length ≤ d*d

theorem short_cap {d : ℕ} {a : Candidate.Result d} (h : Short a) :
    (Candidate.record a).length ≤ (d+2)^5 := by
  apply Meet.tag_length
  apply Meet.projected_compact
  exact fun z e => by rw [sq]; exact h z e

theorem compact_eq {d : ℕ} (a : Candidate.Result d) : answers (Window.compact a) = answers a := by
  cases a with
  | none => rfl
  | some z =>
    change RightSet (listGroup (compressGenerators z.generators)) z.rep = _
    rw [listGroup_compressGenerators]
    rfl

theorem compact_short {d : ℕ} (a : Candidate.Result d) : Short (Window.compact a) := by
  intro z e
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp e
  simpa only [Nat.card_fin] using compressGenerators_length
    (MonoidHom.id (Maps d)) Function.injective_id r.generators

theorem record_eq {d : ℕ} (a : Candidate.Result d) :
    Candidate.record a = (Faithful.Payload.cosetCodec d).option.put a := by
  cases a <;> simp [Candidate.record,Solvable.reply,GeneratorCoset.project]

theorem compact_word {a : ∀ i, Candidate.Result (n i)} (hn : Num Γ n)
    (h : Word Γ (fun i => Candidate.record (a i))) :
    Word Γ (fun i => Candidate.record (Window.compact (a i))) :=
  (Restrict.compact_word (r := a) hn (h.congr fun i => record_eq (a i))).congr fun _ =>
    (record_eq _).symm

def unite {d r : ℕ} (a : Fin r → Candidate.Result d) :=
  Window.compact (GeneratorCoset.merge (List.ofFn a))

theorem unite_exact {d r : ℕ} (a : Fin r → Candidate.Result d) {T : Set (Maps d)}
    (h : ∀ g, g ∈ T ↔ ∃ i, g ∈ answers (a i)) (e : TernaryClosed T) :
    answers (unite a) = T := by
  have q : (⋃ z ∈ List.ofFn a, (GeneratorCoset.interpret z).solutions) = T := by
    ext g
    simp only [h,answers,Set.mem_iUnion,List.mem_ofFn,exists_prop]
    constructor
    · rintro ⟨z,⟨i,rfl⟩,p⟩; exact ⟨i,p⟩
    · rintro ⟨i,p⟩; exact ⟨a i,⟨i,rfl⟩,p⟩
  rw [unite,compact_eq,answers,GeneratorCoset.merge_correct _ (q ▸ e),q]

theorem raw_eq {d : ℕ} (l : List (Candidate.Result d)) :
    Listed.Merge.raw d (Codec.nat.put l.length ++ l.flatMap Candidate.record) =
      Candidate.record (GeneratorCoset.merge l) := by
  obtain ⟨s,hs,_⟩ := RightAction.exists_short_generators (Maps d)
  let D : Faithful.Numbered d d (Maps d) :=
    ⟨MonoidHom.id _,Function.injective_id,s,hs,GammaHat.perm (by simp)⟩
  have a := Listed.Merge.raw_eq D l
  rw [Listed.Merge.stream_eq] at a
  exact a

theorem unite_word {a : ∀ i, Fin (m i) → Candidate.Result (n i)} (hn : Num Γ n) (hm : Num Γ m)
    (h : View Γ (fun i j => Candidate.record (a i j))) :
    Word Γ (fun i => Candidate.record (unite (a i))) := by
  have p := (h.lift m).get (j := Sigma.snd) (Num.finIndex Γ m)
  have r := Word.tabulateFin hm (f := fun i j => Candidate.record (a i j)) p
  apply compact_word (a := fun i => GeneratorCoset.merge (List.ofFn (a i))) hn
  apply Word.congr (Listed.Merge.raw_word hn (hm.put.append r))
  intro i
  simpa only [List.ofFn_eq_map,List.flatMap_def,List.map_map,Function.comp_def,List.length_map,List.length_finRange]
    using raw_eq (List.ofFn (a i))

end GIE.Boundary
