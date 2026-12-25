module

public import GIMachine.First.Image.Visible
public import GIMachine.First.Image.Enumeration
public import GIMachine.First.Scan.Iterate

@[expose] public section

/-!
# Computing the threshold comparison and its successful list

The paired search can be used directly on a single list of permutations.
We duplicate the input column and project the first output column. Only
the successful branch needs to inspect the representatives.
-/

namespace GI.RAM.First.Image

open Formula Tables.Fixed
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {l : (a : α) → List (Perm (n a))}

theorem PermList.doubles (h : PermList Γ l) (hn : Num Γ n) :
    Scan.Batch Γ (fun a => Image.doubles (l a)) := by
  have hg := h.entries hn
  let c := fun a => (Tables.Packet.columnCodec (n a) (n a)).put
  have body := Restrict.flatMap_word (l := l) (f := fun a g => c a (g,g))
    h.count (Word.append hg hg)
  apply (h.count.put.append body).congr
  intro a
  change _ = Codec.nat.put (Image.doubles (l a)).length ++
    (Image.doubles (l a)).flatMap (c a)
  rw [Image.doubles,List.length_map,List.flatMap_map]

theorem project {s : (a : α) → List (Scan.Pair (n a) (n a))}
    (h : Scan.Batch Γ s) (hn : Num Γ n) :
    PermList Γ (fun a => (s a).map Prod.fst) := by
  apply PermList.build (h.count.congr (fun _ => (List.length_map _).symm))
  apply (Restrict.flatMap_word (l := s)
    (f := fun a r => (Codec.permutation (n a)).put r.1) h.count
    (h.entries hn hn).left).congr
  intro a
  rw [List.flatMap_map]

namespace Data

variable {d k : α → ℕ} {x : (a : α) → ImageTask (d a) (k a)}
    {U : (a : α) → Node (x a)}

theorem scanned (h : Data Γ x) (hu : Given Γ x U) :
    Scan.Optional Γ (fun a => scan (U a) (SplitWork.threshold (x a))) :=
  Scan.optional_result h.size h.size h.bound (hu.doubles h.size)

theorem small (h : Data Γ x) (hu : Given Γ x U)
    (lt : ∀ a, (Node.bot (x a)).group < (U a).group) :
    Num Γ (fun a => bit ((Node.bot (x a)).width (U a) ≤ SplitWork.threshold (x a))) := by
  apply Word.congr (Word.iteTop (h.scanned hu) (Num.const Γ 1).ones (Num.const Γ 0).ones)
  intro a
  dsimp only
  by_cases hle : (Node.bot (x a)).width (U a) ≤ SplitWork.threshold (x a)
  · simp only [scan_eq (U a) (lt a).le,ite_eq_left hle,bit_true hle]
    rfl
  · simp only [scan_eq (U a) (lt a).le,ite_eq_right hle,bit_false hle]
    rfl

theorem enumeration (h : Data Γ x) (hu : Given Γ x U)
    (lt : ∀ a, (Node.bot (x a)).group < (U a).group)
    (le : ∀ a, (Node.bot (x a)).width (U a) ≤ SplitWork.threshold (x a)) :
    Visible Γ x (fun a => ((Node.bot (x a)).enumerate (U a) (lt a).le).reps) := by
  apply Word.congr (project (h.scanned hu).batch h.size)
  intro a
  dsimp only
  rw [scan_eq (U a) (lt a).le,ite_eq_left (le a),Option.getD_some,doubles]
  simp only [List.map_map,Function.comp_def]

end Data

end GI.RAM.First.Image
