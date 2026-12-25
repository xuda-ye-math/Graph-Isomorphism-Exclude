module

public import GIMachine.First.Atom.Number
public import GIMachine.First.Atom.Probe.Tables
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Reading an induced permutation from two rows of labels

A child point has a unique label among child points. Its parent witnesses
need not be unique. We use the first witness, move it by the visible
permutation and locate the resulting label among the child points.
-/

noncomputable section

namespace GI.RAM.First.Atom.Rename

open Formula Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

/-- Labels in point order, stored without a length field. -/
def Row (Γ : Context α) {n : α → ℕ} (f : ∀ a, Fin (n a) → ℕ) :=
  Word Γ (fun a => fields (List.ofFn (f a)))

namespace Row

variable {f : ∀ a, Fin (n a) → ℕ}

theorem index (hn : Num Γ n) :
    Row Γ (fun a => @Fin.val (n a)) := by
  apply (Word.tabulateFin hn (f := fun _ i => Codec.nat.put i.val)
    (Num.finIndex Γ n).put).congr
  intro a
  rw [fields, List.flatMap_def, List.map_ofFn]
  rfl

theorem ofPoints (v : α → View) (c : ∀ a, (v a).X → ℕ)
    (h : Word Γ (fun a => fields ((v a).D.points.map (c a)))) :
    Row Γ (fun a i => c a ((v a).e.symm i)) := by
  apply h.congr
  intro a
  rw [List.ofFn_eq_map, ← (v a).order, List.map_map]
  simp [Function.comp_def]

theorem liftFin (h : Row Γ f) (k : α → ℕ) :
    Row (Γ.bindFin k) (fun z => f z.1) := Word.liftFin h k

theorem read (h : Row Γ f) {i : ∀ a, Fin (n a)} (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => f a (i a)) := by
  apply (Word.field h hi).congr
  intro a
  rw [field_fields _ _ (by simp), List.getElem_ofFn]

theorem locate (h : Row Γ f) (hn : Num Γ n) {x : α → ℕ} (hx : Num Γ x)
    (he : ∀ a, ∃ j, f a j = x a) :
    ∃ i : ∀ a, Fin (n a), Num Γ (fun a => (i a).val) ∧ ∀ a, f a (i a) = x a := by
  have least (a : α) : ∃ i, f a i = x a ∧ ∀ j, j.val < i.val → f a j ≠ x a := by
    let hits := Finset.univ.filter (fun j => f a j = x a)
    have nonempty : hits.Nonempty := by
      obtain ⟨j, hj⟩ := he a
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨i, hi, min⟩ := Finset.exists_min_image hits Fin.val nonempty
    refine ⟨i, (Finset.mem_filter.mp hi).2, fun j lt hit => ?_⟩
    exact (Nat.not_le_of_gt lt) (min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩))
  choose i hit miss using least
  refine ⟨i, firstFin hn (p := fun a j => f a j = x a) ?_ i hit miss, hit⟩
  have read := (h.liftFin n).read (i := Sigma.snd) (Num.finIndex Γ n)
  apply (read.iteEq (hx.liftFin n) (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  by_cases e : f z.1 z.2 = x z.1 <;> simp [bit, e]

end Row

variable {f : ∀ a, Fin (n a) → ℕ} {g : ∀ a, Fin (m a) → ℕ}

theorem table {u : ∀ a, Perm (n a)} {w : ∀ a, Perm (m a)}
    (hn : Num Γ n) (hm : Num Γ m) (hu : Scan.Table Γ u)
    (hf : Row Γ f) (hg : Row Γ g) (inj : ∀ a, Function.Injective (g a))
    (covers : ∀ a j, ∃ i, f a i = g a j)
    (step : ∀ a i j, f a i = g a j → f a (u a i) = g a (w a j)) :
    Scan.Table Γ w := by
  apply Scan.table hm
  have value := (hg.liftFin m).read (i := Sigma.snd) (Num.finIndex Γ m)
  obtain ⟨i, hi, hi'⟩ := (hf.liftFin m).locate (hn.liftFin m) value (fun z => covers z.1 z.2)
  have moved := (hu.liftFin m).apply (j := i) hi
  have label := (hf.liftFin m).read (i := fun z => u z.1 (i z)) moved
  have image (z : Σ a, Fin (m a)) := step z.1 (i z) z.2 (hi' z)
  obtain ⟨j, hj, hj'⟩ := (hg.liftFin m).locate (hm.liftFin m) label
    (fun z => ⟨w z.1 z.2, (image z).symm⟩)
  exact hj.congr (fun z => congrArg Fin.val (inj z.1 ((hj' z).trans (image z))))

theorem lists {B : α → Type} (s : ∀ a, List (B a))
    (u : ∀ a, B a → Perm (n a)) (w : ∀ a, B a → Perm (m a))
    (hn : Num Γ n) (hm : Num Γ m) (hs : PermList Γ (fun a => (s a).map (u a)))
    (hf : Row Γ f) (hg : Row Γ g) (inj : ∀ a, Function.Injective (g a))
    (covers : ∀ a j, ∃ i, f a i = g a j)
    (step : ∀ a x i j, f a i = g a j → f a (u a x i) = g a (w a x j)) :
    PermList Γ (fun a => (s a).map (w a)) := by
  let k := fun a => (s a).length
  apply Probe.mapTables (l := s) w (Probe.count (l := s) (f := u) hs)
  exact table (hn.liftFin k) (hm.liftFin k) (Probe.entries (l := s) (f := u) hs hn)
    (hf.liftFin k) (hg.liftFin k) (fun z => inj z.1) (fun z => covers z.1)
    (fun z => step z.1 ((s z.1).get z.2))

end GI.RAM.First.Atom.Rename
