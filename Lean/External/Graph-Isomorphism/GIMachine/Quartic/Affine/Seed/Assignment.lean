module

public import GIMachine.First.Wreath.Greedy.Program
public import GIMachine.First.Wreath.LeftWord
public import GIMachine.First.Scan.Permutations

@[expose] public section

/-!
# Independent transporters from a matrix of local cosets

Keep the original row and column order throughout the greedy walk. A
successful walk determines the representative, the single-coordinate
generators and the cross-row exchanges in the order of the grid solver.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open GI.Tables GI.Faithful Formula GI.RAM.First.Blocks

variable {G : Type} [Group G] {d n : ℕ} (R : Numbered d n G) (t : Grid G)

def matrix := (Packet.matrixCodec n t.rows).put
  (fun i j => (t.cell i j).map (GeneratorCoset.project R.action))

def instanceOfGrid : Greedy.Instance :=
  ⟨n,t.rows,1,[],[],fun i j => (t.cell i j).map (GeneratorCoset.project R.action)⟩

theorem matching : (instanceOfGrid R t).result = t.find := by
  have h : (instanceOfGrid R t).edge = t.edge := by
    funext i j
    exact Option.isSome_map
  rw [Greedy.Instance.result,Greedy.rounds_eq,h]
  rfl

def independent : Option (GeneratorCoset (Perm (t.rows + t.rows*n))) :=
  match h : t.find with
  | none => none
  | some _ => some ((t.success h).coset.project (number R t.rows))

def extract (b : Bits) :=
  if b.headD false then true :: left (inspect b.tail) else [false]

theorem extract_eq :
    extract (Greedy.reply (instanceOfGrid R t) (instanceOfGrid R t).result) =
      Meet.tag (independent R t) := by
  rw [matching,independent]
  split
  next h => rw [h]; rfl
  next σ h =>
    conv => lhs; rw [h]
    let v := Greedy.complete (instanceOfGrid R t) σ
    have hv : Represents R (t.success h) v := ⟨rfl,fun _ _ => rfl⟩
    change true :: left (inspect v.encode) = true :: _
    rw [inspect_eq]
    exact congrArg (List.cons true) hv.left_eq

variable {α : Type} {Γ : Context α}

theorem extract_word {b : α → Bits} (h : Word Γ b) : Word Γ (fun a => extract (b a)) :=
  h.iteTop ((Word.bit _ true).append (left_word (readable (tail_word h)))) (Word.bit _ false)

theorem greedy_word {v : α → Greedy.Instance} (h : Word Γ (fun a => (v a).wire)) :
    Word Γ (fun a => Greedy.reply (v a) (v a).result) := by
  have t := Greedy.walk_word h
  exact (t.iteTop ((Word.bit _ true).append
    ((Greedy.leading_word h).append ((Greedy.current_word t).append (Greedy.body_word h))))
      (Word.bit _ false)).congr (fun _ => Greedy.emitReply_eq _)

section

variable {H : α → Type} [∀ a, Group (H a)] {D s : α → ℕ}
    (S : ∀ a, Numbered (D a) (s a) (H a)) (T : ∀ a, Grid (H a))

theorem independent_word (hs : Num Γ s) (hq : Num Γ (fun a => (T a).rows))
    (hm : Word Γ (fun a => matrix (S a) (T a))) :
    Word Γ (fun a => Meet.tag (independent (S a) (T a))) := by
  have empty := Word.const Γ (Codec.nat.put 0)
  have wire : Word Γ (fun a => (instanceOfGrid (S a) (T a)).wire) :=
    hs.put.append (hq.put.append (Word.append (Scan.Table.identity hs)
      (empty.append (empty.append hm))))
  exact (extract_word (greedy_word (v := fun a => instanceOfGrid (S a) (T a)) wire)).congr
    (fun _ => extract_eq _ _)

end
end GI.RAM.First.Quartic.Inflation.Affine.Seed
