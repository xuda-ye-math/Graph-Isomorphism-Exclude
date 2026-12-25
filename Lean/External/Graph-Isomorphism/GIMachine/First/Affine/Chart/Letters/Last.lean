module

public import GIMachine.First.Atom.Probe.Prune
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Keeping the last representative of each value

The map into profile sets is used only in the proof. A rightward
comparison against all later positions produces the representatives
in precisely the order of the deduplicated image list.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters

open Formula Image GI.Faithful

namespace Last

variable {X Y : Type} (f : X → Y) (l : List X)

def fresh (i : Fin l.length) : Prop :=
  ∀ j : Fin l.length, i < j → f (l.get i) ≠ f (l.get j)

variable [DecidableEq Y]

instance (i : Fin l.length) : Decidable (fresh f l i) := by
  unfold fresh
  infer_instance

def row (i : Fin l.length) : List X := if fresh f l i then [l.get i] else []

def keep := (List.ofFn (row f l)).flatten

omit [DecidableEq Y] in
theorem head (x : X) : fresh f (x :: l) 0 ↔ f x ∉ l.map f := by
  unfold fresh
  erw [Fin.forall_fin_succ]
  simp only [lt_self_iff_false, false_implies, true_and, List.get_cons_zero,
    show ∀ i : Fin l.length, 0 < i.succ from fun i => Nat.zero_lt_succ i.val,
    true_implies, List.mem_map]
  constructor
  · rintro h ⟨y,hy,e⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
    exact h i e.symm
  · intro h i he
    exact h ⟨l.get i, l.get_mem i, he.symm⟩

theorem tail (x : X) (i : Fin l.length) : row f (x :: l) i.succ = row f l i := by
  have e : fresh f (x :: l) i.succ ↔ fresh f l i := by
    unfold fresh
    erw [Fin.forall_fin_succ]
    simp only [Fin.not_lt_zero, false_implies, true_and, Fin.succ_lt_succ_iff]
    rfl
  simp only [row, e]
  rfl

theorem map : (keep f l).map f = (l.map f).dedup := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : keep f (x :: l) = row f (x :: l) 0 ++ keep f l := by
      rw [keep, List.ofFn_succ, List.flatten_cons]
      simp only [tail, keep]
    rw [e, List.map_append, ih, List.map_cons, row, List.get_cons_zero]
    by_cases h : f x ∈ l.map f
    · rw [ite_eq_right (mt (head f l x).mp (not_not.mpr h)), List.dedup_cons_of_mem h]
      rfl
    rw [ite_eq_left ((head f l x).mpr h), List.dedup_cons_of_notMem h]
    rfl

end Last

variable {α : Type} {Γ : Context α} {n : α → ℕ} {P Q : α → Prop}

theorem implies (hp : Num Γ (fun a => bit (P a))) (hq : Num Γ (fun a => bit (Q a))) :
    Num Γ (fun a => bit (P a → Q a)) := by
  apply (bit_not (bit_and hp (bit_not hq))).congr
  intro a
  simp only [not_and, not_not]

theorem equivalent (hp : Num Γ (fun a => bit (P a))) (hq : Num Γ (fun a => bit (Q a))) :
    Num Γ (fun a => bit (P a ↔ Q a)) := by
  apply (bit_and (implies hp hq) (implies hq hp)).congr
  intro a
  rw [iff_iff_implies_and_implies]

theorem every {X : α → Type} {l : ∀ a, List (X a)} {p : ∀ a, X a → Prop}
    (hl : Num Γ (fun a => (l a).length))
    (hp : Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit (p z.1 ((l z.1).get z.2)))) :
    Num Γ (fun a => bit (∀ x ∈ l a, p a x)) := by
  apply (noneFin hl (p := fun a i => ¬p a ((l a).get i)) (bit_not hp)).congr
  intro a
  simp only [not_not]
  congr 1
  apply propext
  constructor
  · intro h x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact h i
  · exact fun h i => h _ (List.get_mem _ _)

theorem keep_column {X Y : α → Type} [∀ a, DecidableEq (Y a)]
    {l : ∀ a, List (X a)} (f : ∀ a, X a → Y a) (v : ∀ a, X a → Perm (n a))
    (hn : Num Γ n) (hv : PermList Γ (fun a => (l a).map (v a)))
    (hp : Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit (Last.fresh (f z.1) (l z.1) z.2))) :
    PermList Γ (fun a => (Last.keep (f a) (l a)).map (v a)) := by
  have hl := Atom.Probe.count (l := l) (f := v) hv
  have g := Atom.Probe.entries (l := l) (f := v) hv hn
  have q := Atom.Probe.singleIf (p := fun z => Last.fresh (f z.1) (l z.1) z.2) g hp
  apply Word.congr (Atom.Probe.tabTables
    (l := fun a i => if Last.fresh (f a) (l a) i then [v a ((l a).get i)] else []) hl q)
  intro a
  simp only [Last.keep, List.map_flatten, List.map_ofFn, Function.comp_def, Last.row]
  congr 3
  funext i
  split <;> rfl

end GI.RAM.First.Affine.Chart.Letters
