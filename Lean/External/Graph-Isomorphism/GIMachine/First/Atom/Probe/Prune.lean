module

public import GIMachine.First.Atom.Probe.Lists
public import GIMachine.First.Scan.Prune

@[expose] public section

/-!
# Keeping the first orbit representative

A numerical label distinguishes point images. The same comparison works
for a single point and for an ordered pair of points.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image
open GI.Faithful (Perm)

section First

variable {G X : Type} [Group G] [DecidableEq X] (ρ : RightAction G X) (x : X)

def Earlier (l : List G) (i : Fin l.length) : Prop :=
  ∀ j : Fin l.length, j < i → ρ.act x (l.get j) ≠ ρ.act x (l.get i)

instance earlierDec (l : List G) (i : Fin l.length) : Decidable (Earlier ρ x l i) := by
  unfold Earlier
  infer_instance

def row (l : List G) (i : Fin l.length) : List G :=
  if Earlier ρ x l i then [l.get i] else []

theorem row_zero (g : G) (l : List G) : row ρ x (g :: l) 0 = [g] := by
  have h : Earlier ρ x (g :: l) 0 := fun j hj => False.elim (Fin.not_lt_zero j hj)
  rw [row, ite_eq_left h, List.get_cons_zero]

theorem row_succ (g : G) (l : List G) (i : Fin l.length) :
    row ρ x (g :: l) i.succ = (row ρ x l i).filter fun y => decide (ρ.act x y ≠ ρ.act x g) := by
  have e : Earlier ρ x (g :: l) i.succ ↔
      ρ.act x g ≠ ρ.act x (l.get i) ∧ Earlier ρ x l i := by
    unfold Earlier
    erw [Fin.forall_fin_succ]
    simp only [List.get_cons_zero, show 0 < i.succ from Nat.zero_lt_succ _, true_implies,
      Fin.succ_lt_succ_iff]
    rfl
  by_cases h : Earlier ρ x l i
  · by_cases he : ρ.act x g = ρ.act x (l.get i)
    · rw [row, ite_eq_right (fun k => (e.mp k).1 he), row, ite_eq_left h,
        List.filter_cons, decide_eq_false (not_not.mpr he.symm)]
      rfl
    · rw [row, ite_eq_left (e.mpr ⟨he,h⟩), row, ite_eq_left h,
        List.filter_cons, decide_eq_true (Ne.symm he)]
      rfl
  · rw [row, ite_eq_right (fun k => h (e.mp k).2), row, ite_eq_right h]
    rfl

theorem prune_eq (l : List G) : Sift.prune ρ x l = (List.ofFn (row ρ x l)).flatten := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [Sift.prune, ih, List.filter_flatten, List.map_ofFn, List.ofFn_succ,
      List.flatten_cons, row_zero]
    simp only [Function.comp_def, row_succ, List.singleton_append]

def earlierCount (k : G → ℕ) (l : List G) (i : Fin l.length) : ℕ :=
  ∑ j : Fin l.length, if j.val < i.val then
    (if k (l.get j) = k (l.get i) then 1 else 0) else 0

theorem earlier_zero (k : G → ℕ)
    (hk : ∀ g h, k g = k h ↔ ρ.act x g = ρ.act x h)
    (l : List G) (i : Fin l.length) : earlierCount k l i = 0 ↔ Earlier ρ x l i := by
  rw [earlierCount, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Earlier, hk]

end First

variable {α : Type} {Γ : Context α} {n b : α → ℕ}

theorem tabTables {l : (a : α) → Fin (b a) → List (Perm (n a))}
    (hb : Num Γ b) (hl : PermList (Γ.bindFin b) (fun z => l z.1 z.2)) :
    PermList Γ (fun a => (List.ofFn (l a)).flatten) := by
  apply PermList.build
  · apply (Num.sumFin hb (f := fun a i => (l a i).length) hl.count).congr
    intro a
    rw [List.length_flatten, List.map_ofFn, Fin.sum_ofFn]
    rfl
  apply (Word.tabulateFin hb
    (f := fun a i => (l a i).flatMap (Codec.permutation (n a)).put) hl.data).congr
  intro a
  rw [Scan.flatten_bits, List.map_ofFn]
  rfl

variable (v : α → View) (s : ∀ a, List (v a).G)

theorem earlier_num (k : ∀ a, (v a).G → ℕ)
    (hl : Num Γ (fun a => (s a).length))
    (hk : Num (Γ.bindFin fun a => (s a).length) (fun z => k z.1 ((s z.1).get z.2))) :
    Num (Γ.bindFin fun a => (s a).length)
      (fun z => earlierCount (k z.1) (s z.1) z.2) := by
  let m := fun a => (s a).length
  let Δ := Γ.bindFin m
  let t := fun z : Σ a, Fin (m a) => m z.1
  have cur := hk.liftFin t
  have prev : Num (Δ.bindFin t) (fun z => k z.1.1 ((s z.1.1).get z.2)) := by
    apply hk.pull (Δ := Δ.bindFin t) (fun z => ⟨z.1.1,z.2⟩) (Option.map some)
    rintro (_ | i) z <;> rfl
  exact Num.sumFin (hl.liftFin m) (f := fun z j =>
    if j.val < z.2.val then
      (if k z.1 ((s z.1).get j) = k z.1 ((s z.1).get z.2) then 1 else 0) else 0)
    ((Num.finIndex Δ t).iteLt ((Num.finIndex Γ m).liftFin t)
      (prev.iteEq cur (Num.const _ 1) (Num.const _ 0)) (Num.const _ 0))

theorem prune {X : α → Type} [∀ a, DecidableEq (X a)]
    (ρ : ∀ a, RightAction (v a).G (X a)) (x : ∀ a, X a)
    (k : ∀ a, (v a).G → ℕ)
    (he : ∀ a g h, k a g = k a h ↔ (ρ a).act (x a) g = (ρ a).act (x a) h)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hk : Num (Γ.bindFin fun a => (s a).length) (fun z => k z.1 ((s z.1).get z.2))) :
    PermList Γ (fun a => (Sift.prune (ρ a) (x a) (s a)).map (v a).act) := by
  have hl := length v s hs
  have c := earlier_num v s k hl hk
  have p : Num (Γ.bindFin fun a => (s a).length)
      (fun z => bit (Earlier (ρ z.1) (x z.1) (s z.1) z.2)) := by
    apply (c.iteEq (Num.const _ 0) (Num.const _ 1) (Num.const _ 0)).congr
    intro z
    simp only [earlier_zero _ _ _ (he _)]
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  have hr := singleIf (p := fun z => Earlier (ρ z.1) (x z.1) (s z.1) z.2)
    (read v s hn hs) p
  apply Word.congr (tabTables (l := fun a i =>
    if Earlier (ρ a) (x a) (s a) i then [(v a).act ((s a).get i)] else []) hl hr)
  intro a
  simp only [prune_eq, List.map_flatten, List.map_ofFn, Function.comp_def, row]
  congr 3
  funext i
  split <;> rfl

end GI.RAM.First.Atom.Probe
