module

public import GIMachine.First.Affine.Refine.Path
public import GIMachine.First.Image.Capped
public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# Encoding two subgroup endpoints and reading a bounded group order

At any depth the state holds just the lower and upper lists of generators.
Each list starts with its count. The order is separately available by
running the capped enumeration from the trivial subgroup. This includes
the trivial group itself.
-/

namespace GI.RAM.First.Affine.Refine

open Formula GI.Tables.Fixed Image

variable {d k : ℕ} {x : ImageTask d k}

def Span.wire (S : Span x) := node S.bot ++ node S.top

theorem node_size (U : Node x) : (node U).length ≤ capacity x.b := by
  apply Atom.Probe.list_size (b := x.b*x.b)
  rw [visible, List.length_map, ← pow_two]
  exact U.length

theorem Span.space (S : Span x) :
    S.wire.length ≤ capacity x.b + capacity x.b := by
  rw [wire, List.length_append]
  exact Nat.add_le_add (node_size S.bot) (node_size S.top)

theorem bottom_width (U : Node x) :
    (Node.bot x).width U = Nat.card U.group := by
  have h : (Node.bot x).group ≤ U.group := bot_le
  rw [Node.width_exact _ _ h, ← (Node.bot x).card_mul U h,
    show Nat.card (Node.bot x).group = 1 from Subgroup.card_bot, Nat.one_mul]

section Formulas

variable {α : Type} {Γ : Context α} {d k : α → ℕ} {x : ∀ a, ImageTask (d a) (k a)}
    {U : ∀ a, Node (x a)} {tail : α → Bits}

theorem capacity_num (h : Image.Data Γ x) :
    Num Γ (fun a => capacity (x a).b) :=
  Atom.Probe.space_num h.size (h.size.mul h.size)

theorem split_node (hn : Num Γ (fun a => (x a).b))
    (hw : Word Γ (fun a => node (U a) ++ tail a)) :
    Given Γ x U ∧ Word Γ tail := by
  have count : Num Γ (fun a => (visible (U a)).length) := by
    apply hw.headField.congr
    intro a
    change field (Codec.nat.put _ ++ (visible (U a)).flatMap _ ++ tail a) 0 = _
    rw [List.append_assoc, field_zero]
  have endWord : Word Γ tail := by
    apply (hw.afterFields (((hn.add (Num.const _ 1)).mul count).add (Num.const _ 1))).congr
    intro a
    let l := visible (U a)
    let C := (Codec.permutation (x a).b).put
    change afterFields (Codec.nat.put l.length ++ l.flatMap C ++ tail a)
      (((x a).b + 1) * l.length + 1) = _
    rw [List.append_assoc, Restrict.after_succ]
    exact Restrict.after_perms l (tail a) 0
  exact ⟨(Restrict.before_word hw endWord).congr (fun a =>
    Restrict.before_append (node (U a)) (tail a)), endWord⟩

theorem endpoints {S : ∀ a, Span (x a)} (h : Image.Data Γ x)
    (hw : Word Γ (fun a => (S a).wire)) :
    Given Γ x (fun a => (S a).bot) ∧ Given Γ x (fun a => (S a).top) :=
  split_node (U := fun a => (S a).bot) (tail := fun a => node (S a).top) h.size hw

theorem order_num (h : Image.Data Γ x) (hu : Given Γ x U)
    (cap : ∀ a, Nat.card (U a).group ≤ SplitWork.threshold (x a)) :
    Num Γ (fun a => Nat.card (U a).group) := by
  have out := project (h.scanned hu).batch h.size
  apply out.count.congr
  intro a
  have e : (Node.bot (x a)).group ≤ (U a).group := bot_le
  have le := (bottom_width (U a)).le.trans (cap a)
  rw [scan_eq (U a) e, ite_eq_left le, Option.getD_some, doubles,
    List.length_map, List.length_map, List.length_map, Node.count, bottom_width]

end Formulas
end GI.RAM.First.Affine.Refine
