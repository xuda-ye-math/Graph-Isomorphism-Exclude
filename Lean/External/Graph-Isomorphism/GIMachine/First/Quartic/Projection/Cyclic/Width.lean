module

public import GIMachine.First.Quartic.Projection.Listed.Wire
public import GIMachine.Graph.Rooted.Formula.Tabulate

@[expose] public section

/-!
# Fresh data created by a step of the listed traversal

A test first compresses the incoming pair. It can then introduce one
short answer or a list of branches with a common Schreier list. The
same bounds apply to any leaf procedure, since its output is always
compressed before it is put on the stack.
-/

namespace GI.RAM.QuarticProjection.Cyclic.Space

open GI.Faithful GI.Position GI.Position.Equalizer Listed Formula

def count (n B : ℕ) :=
  let k := (n+n)*(n+n)
  k + B*(2*k)

def wire (n B : ℕ) :=
  let k := count n B
  let w := Payload.permBound (n+n)
  k+1 + k*w + w + 1

def fresh (n B : ℕ) :=
  let f := 2*wire n B + 1
  B*f + f

theorem fresh_num {α : Type} {Γ : Context α} {n B : α → ℕ}
    (hn : Num Γ n) (hb : Num Γ B) : Num Γ (fun a => fresh (n a) (B a)) := by
  have one := Num.const Γ 1
  have two := Num.const Γ 2
  have m := hn.add hn
  have k := m.mul m
  have c := k.add (hb.mul (two.mul k))
  have perm := (m.add one).add (m.mul (m.add one))
  have w := (((c.add one).add (c.mul perm)).add perm).add one
  have f := (two.mul w).add one
  exact (hb.mul f).add f

variable (M : Model) {B : ℕ}

theorem coset_size (p : M.Pair) (h : p.generators.length ≤ count M.n B) :
    (M.coset p).length + 1 ≤ wire M.n B := by
  let n := M.n+M.n
  let v := p.project M.action
  have hl : v.generators.length ≤ count M.n B := by
    rw [show v.generators = p.generators.map M.action from rfl,List.length_map]
    exact h
  have lim := (Codec.permutation n).list_length_le v.generators (Payload.permBound n)
    (fun g _ => Codec.permutation_length_le g)
  change (((Codec.permutation n).list.put v.generators) ++
    (Codec.permutation n).put v.rep).length + 1 ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_right (Nat.add_le_add
    (lim.trans (Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl)))
    (Codec.permutation_length_le _)) _

theorem compact_count (p : M.Pair) :
    (M.compact p).generators.length ≤ (M.n+M.n)*(M.n+M.n) := by
  have hi := Wreath.square_injective M.u M.inj
  let _ := Finite.of_injective _ hi
  have h := compressWith_length M.action hi (member_spec M.R) p.generators
  rw [Nat.card_fin] at h
  exact h

theorem short_answer (B : ℕ) (z : Option M.Pair) :
    (M.answer (M.shorten z)).length ≤ wire M.n B := by
  cases z with
  | none => exact Nat.le_add_left 1 _
  | some p =>
    change (true :: M.coset (M.compact p)).length ≤ _
    exact coset_size M _ ((compact_count M p).trans (Nat.le_add_right _ _))

theorem spread_count (I : M.SetOfSlots) (p : M.Pair) (hb : 2^M.q ≤ B) :
    (M.spread I p).length ≤ B := by
  refine (spread_length (positions M.w) I p).trans ?_
  rwa [Fintype.card_finset,Fintype.card_fin]

theorem spread_entry (I : M.SetOfSlots) (p z : M.Pair) (hb : 2^M.q ≤ B)
    (hz : z ∈ M.spread I (M.compact p)) : z.generators.length ≤ count M.n B := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  refine (Sift.stabilizerList_length (positions M.w) I (M.compact p).generators).trans ?_
  rw [Fintype.card_finset,Fintype.card_fin]
  exact (Nat.mul_le_mul hb (Nat.mul_le_mul_left 2 (compact_count M p))).trans
    (Nat.le_add_left _ _)

theorem goals_size (l : List M.Pair)
    (h : ∀ z ∈ l, z.generators.length ≤ count M.n B) :
    (M.goals l).length ≤ l.length*(2*wire M.n B+1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [M.goals_cons,List.length_append,Driver.frame_length,List.length_cons,Nat.succ_mul xs.length]
    have head := coset_size M x (h x List.mem_cons_self)
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    omega

theorem spread_size (I : M.SetOfSlots) (p : M.Pair) (hb : 2^M.q ≤ B) :
    (M.goals (M.spread I (M.compact p))).length ≤ fresh M.n B :=
  (goals_size M _ (fun z => spread_entry M I p z hb)).trans
    ((Nat.mul_le_mul_right _ (spread_count M _ _ hb)).trans (Nat.le_add_right _ _))

theorem answer_size (B : ℕ) (z : Option M.Pair) :
    2*(M.answer (M.shorten z)).length + 1 ≤ fresh M.n B :=
  (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (short_answer M B z)) 1).trans
    (Nat.le_add_left _ _)

end GI.RAM.QuarticProjection.Cyclic.Space
