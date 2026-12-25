module

public import GIMachine.First.Atom.Probe.Fix
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# State of a coset search

The empty counted list means failure. A successful state starts with
the representative and continues with the generators. The iteration
visits the original list in order and bounds each intermediate state
by the initial length plus the degree squared and one representative.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

abbrev Answer (v : View) := Option (List v.G × v.G)

def pack {v : View} : Answer v → List v.G
  | none => []
  | some (s,u) => u :: s

def Saved {α : Type} (Γ : Context α) (v : α → View) (r : ∀ a, Answer (v a)) :=
  PermList Γ (fun a => (pack (v := v a) (r a)).map (v a).act)

variable {α : Type} {Γ : Context α} (v : α → View)
    (r : ∀ a, Answer (v a)) (s : ∀ a, List (v a).G) (u : ∀ a, (v a).G)

theorem save (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hu : Scan.Table Γ (fun a => (v a).act (u a))) :
    Saved Γ v (fun a => some (s a,u a)) :=
  hs.cons hu

theorem output (hn : Num Γ (fun a => (v a).n)) (hr : Saved Γ v r) :
    PermList Γ (fun a => ((r a).toList.map Prod.snd).map (v a).act) := by
  apply Word.congr (first (show PermList _ _ from hr) hn)
  intro a
  dsimp only
  cases r a with
  | none => rfl
  | some p => cases p; rfl

theorem current (hn : Num Γ (fun a => (v a).n)) (hr : Saved Γ v r) :
    Scan.Table Γ (fun a => (v a).act (((r a).getD ([],1)).2)) := by
  have h := output v r hn hr
  have h' : PermList Γ (fun a => ((r a).map Prod.snd).toList.map (v a).act) := by
    apply Word.congr h
    intro a
    dsimp only
    cases r a <;> rfl
  apply Word.congr (defaultOne v (fun a => (r a).map Prod.snd) hn h')
  intro a
  dsimp only
  cases r a <;> rfl

theorem tail (hn : Num Γ (fun a => (v a).n)) (hr : Saved Γ v r) :
    PermList Γ (fun a => (((r a).getD ([],1)).1).map (v a).act) := by
  have h : PermList Γ (fun a => (pack (v := v a) (r a)).map (v a).act) := hr
  apply PermList.build
  · apply (h.count.sub (Num.const Γ 1)).congr
    intro a
    cases r a with
    | none => rfl
    | some p => cases p; rfl
  · apply (h.data.afterFields (hn.add (Num.const Γ 1))).congr
    intro a
    cases r a with
    | none =>
      change afterFields [] ((v a).n + 1) = []
      have emp (k : ℕ) : afterFields [] k = [] := by
        induction k with
        | zero => rfl
        | succ k ih => exact ih
      exact emp _
    | some p =>
      obtain ⟨l,g⟩ := p
      exact Restrict.after_perm ((v a).act g) (List.flatMap (Codec.permutation (v a).n).put
        (l.map (v a).act)) 0

theorem attach (o : ∀ a, Option (v a).G)
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ho : PermList Γ (fun a => (o a).toList.map (v a).act)) :
    Saved Γ v (fun a => (o a).map (fun g => (s a,g))) := by
  apply (Word.iteEq ho.count (Num.const Γ 0) (PermList.empty (fun a => (v a).n))
    (ho.append hs)).congr
  intro a
  dsimp only
  cases o a <;> rfl

theorem guardSaved (t : ∀ a, Answer (v a)) (hr : Saved Γ v r) (ht : Saved Γ v t) :
    Saved Γ v (fun a => if (r a).isSome then t a else none) := by
  have h : PermList Γ (fun a => (pack (v := v a) (r a)).map (v a).act) := hr
  apply (Word.iteEq h.count (Num.const Γ 0) (PermList.empty (fun a => (v a).n)) ht).congr
  intro a
  dsimp only
  cases r a with
  | none => rfl
  | some p => cases p; rfl

section Fold

variable {B : α → Type} (l : ∀ a, List (B a))
    (f : ∀ a, Answer (v a) → B a → Answer (v a))

theorem fold_size (a : α)
    (bound : ∀ z t, (pack (v := v a) (f a z t)).length ≤ (v a).n ^ 2 + 1)
    (i : ℕ) :
    (pack (v := v a) (((l a).take i).foldl (f a) (r a))).length ≤
      (pack (v := v a) (r a)).length + ((v a).n ^ 2 + 1) := by
  induction i with
  | zero => exact Nat.le_add_right _ _
  | succ i ih =>
    by_cases hi : i < (l a).length
    · rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (bound _ _).trans (Nat.le_add_left _ _)
    · rwa [List.take_of_length_le (by omega : (l a).length ≤ i + 1),
        ← List.take_of_length_le (by omega : (l a).length ≤ i)]

theorem fold (hn : Num Γ (fun a => (v a).n)) (hr : Saved Γ v r)
    (hl : Num Γ (fun a => (l a).length))
    (bound : ∀ a z t, (pack (v := v a) (f a z t)).length ≤ (v a).n ^ 2 + 1)
    (step : ∀ {β : Type} (Δ : Context β) (e : β → α) (port : Γ.Key → Δ.Key),
      (∀ j b, Δ.val (port j) b = Γ.val j (e b)) →
      ∀ (i : ∀ b, Fin (l (e b)).length), Num Δ (fun b => (i b).val) →
      ∀ z : ∀ b, Answer (v (e b)), Saved Δ (fun b => v (e b)) z →
      Saved Δ (fun b => v (e b)) (fun b => f (e b) (z b) ((l (e b)).get (i b)))) :
    Saved Γ v (fun a => (l a).foldl (f a) (r a)) := by
  let t := fun a i => ((l a).take i).foldl (f a) (r a)
  let w := fun a i =>
    (Codec.permutation (v a).n).list.put ((pack (v := v a) (t a i)).map (v a).act)
  let k := fun a => (l a).length
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  have he : Num Δ (fun z => z.2.val) := (Num.finIndex Γ k).pull id some (fun _ _ => rfl)
  have old : Saved Δ (fun z => v z.1) (fun z => t z.1 z.2.val) := Word.input Δ none
  have next := step Δ Sigma.fst (fun j => some (some j)) (fun _ _ => rfl) Sigma.snd he _ old
  have iter : Word Δ (fun z => w z.1 (z.2.val + 1)) := by
    apply Word.congr next
    intro z
    simp only [w,t,List.take_succ_eq_append_getElem z.2.isLt,List.foldl_append,
      List.foldl_cons,List.foldl_nil,List.get_eq_getElem]
  have len := length v (fun a => pack (v := v a) (r a)) hr
  have sq := (hn.mul hn).congr (fun a => (pow_two (v a).n).symm)
  have cap := space_num hn (len.add (sq.add (Num.const _ 1)))
  apply Word.congr (Word.iterateFin (v := w) hr hl iter cap ?_)
  · intro a
    simp only [w,t,List.take_length]
  · intro a i _
    apply list_size
    rw [List.length_map]
    exact fold_size v r l f a (bound a) i

end Fold

end GI.RAM.First.Atom.Probe
