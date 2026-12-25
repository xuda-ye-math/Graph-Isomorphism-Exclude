module

public import GIMachine.First.Image.Normal
public import GITheory.Group.Services.Search.Probe

@[expose] public section

/-!
# Counted lists with arbitrary source types

The formulas only see permutation tables. A list of source objects may
therefore be traversed by its length and a uniform formula for each
projected entry. Ordering and repeated entries are preserved.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {B : α → Type} {l : (a : α) → List (B a)}

theorem mapTables (f : (a : α) → B a → Perm (n a))
    (hl : Num Γ (fun a => (l a).length))
    (hf : Scan.Table (Γ.bindFin fun a => (l a).length)
      (fun z => f z.1 ((l z.1).get z.2))) :
    PermList Γ (fun a => (l a).map (f a)) := by
  apply PermList.build (hl.congr (fun _ => (List.length_map _).symm))
  apply (Restrict.flatMap_word (l := l)
    (f := fun a g => (Codec.permutation (n a)).put (f a g)) hl hf).congr
  intro a
  rw [List.flatMap_map]

theorem collect (f : (a : α) → B a → List (Perm (n a)))
    (hl : Num Γ (fun a => (l a).length))
    (hf : PermList (Γ.bindFin fun a => (l a).length)
      (fun z => f z.1 ((l z.1).get z.2))) :
    PermList Γ (fun a => (l a).flatMap (f a)) := by
  apply PermList.build
  · apply (Num.sumFin hl (f := fun a i => (f a ((l a).get i)).length) hf.count).congr
    intro a
    rw [List.length_flatMap, ← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (l a) (fun i => (f a i).length))
  apply (Restrict.flatMap_word (l := l)
    (f := fun a g => (f a g).flatMap (Codec.permutation (n a)).put) hl hf.data).congr
  intro a
  rw [List.flatMap_assoc]

variable {f : (a : α) → B a → Perm (n a)}
    {xs : (a : α) → List (Perm (n a))}

theorem count (h : PermList Γ (fun a => (l a).map (f a))) :
    Num Γ (fun a => (l a).length) :=
  h.count.congr (fun _ => List.length_map _)

theorem get (h : PermList Γ (fun a => (l a).map (f a))) (hn : Num Γ n)
    {i : (a : α) → Fin (l a).length} (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => f a ((l a).get (i a))) := by
  let j := fun a => (i a).cast (List.length_map (f a)).symm
  apply Word.congr (h.get hn (i := j) hi)
  intro a
  simp [j]

theorem entries (h : PermList Γ (fun a => (l a).map (f a))) (hn : Num Γ n) :
    Scan.Table (Γ.bindFin fun a => (l a).length)
      (fun z => f z.1 ((l z.1).get z.2)) := by
  let k := fun a => (l a).length
  exact get (l := fun z : Σ a, Fin (k a) => l z.1) (f := fun z => f z.1)
    (h.liftFin k) (hn.liftFin k) (i := Sigma.snd) (Num.finIndex Γ k)

theorem first (h : PermList Γ xs) (hn : Num Γ n) :
    PermList Γ (fun a => (xs a).head?.toList) := by
  have tail := h.data.afterFields (hn.add (Num.const _ 1))
  have top := Restrict.before_word h.data tail
  apply (Word.iteEq h.count (Num.const _ 0) (Word.bit Γ false)
    ((Num.const Γ 1).put.append top)).congr
  intro a
  dsimp only
  cases xs a with
  | nil => rfl
  | cons x l =>
    rw [List.length_cons, ite_eq_right (Nat.succ_ne_zero _), List.flatMap_cons]
    have he : afterFields ((Codec.permutation (n a)).put x ++
        l.flatMap (Codec.permutation (n a)).put) (n a+1) = l.flatMap (Codec.permutation (n a)).put :=
      Restrict.after_perm _ _ 0
    rw [he, Restrict.before_append]
    change _ = Codec.nat.put 1 ++ ((Codec.permutation (n a)).put x ++ [])
    rw [List.append_nil]

theorem singleIf {g : (a : α) → Perm (n a)} {p : α → Prop} [DecidablePred p]
    (hg : Scan.Table Γ g) (hp : Num Γ (fun a => bit (p a))) :
    PermList Γ (fun a => if p a then [g a] else []) := by
  apply (Word.iteEq hp (Num.const _ 1) ((PermList.empty n).cons hg)
    (PermList.empty n)).congr
  intro a
  simp only [bit_eq]
  split <;> rfl

end GI.RAM.First.Atom.Probe
