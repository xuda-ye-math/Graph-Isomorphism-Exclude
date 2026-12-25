module

public import GIMachine.First.Affine.Chart.Locate.Support
public import GIMachine.First.Atom.Grow.Outside
public import GIMachine.First.Atom.Probe.Orbit
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Scanning the transversal for a maximal subgroup

Maintain the generators after processing a prefix. For a new
representative, keep the proposed enlargement if an original
generator is still outside. The stored list gains at most one
entry per representative.
-/

namespace GI.RAM.First.Affine.Chart.Locate.Subgroup

open Formula Image Atom GI.Tables.Fixed.Recognition

def nextList (v : View) (s t : List v.G) (g : v.G) : List v.G :=
  match v.D.outside s (g :: t) with
  | none => t
  | some _ => g :: t

theorem enlarge_snoc (v : View) (s t l : List v.G) (g : v.G) :
    enlarge v.D s t (l ++ [g]) = nextList v s (enlarge v.D s t l) g := by
  induction l generalizing t with
  | nil =>
    rw [List.nil_append,enlarge,enlarge,nextList]
    cases v.D.outside s (g :: t) <;> rfl
  | cons x l ih =>
    rw [List.cons_append,enlarge,enlarge]
    split <;> exact ih _

variable {α : Type} {Γ : Context α} (v : α → View) (s t : ∀ a, List (v a).G)

theorem next_word (g : ∀ a, (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ht : PermList Γ (fun a => (t a).map (v a).act))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    PermList Γ (fun a => (nextList (v a) (s a) (t a) (g a)).map (v a).act) := by
  have add : PermList Γ (fun a => (g a :: t a).map (v a).act) := ht.cons hg
  have test := Grow.outside v s (fun a => g a :: t a) hn hs add
  apply (Word.iteEq test.count (Num.const _ 0) ht add).congr
  intro a
  dsimp only [nextList]
  cases (v a).D.outside (s a) (g a :: t a) <;> rfl

theorem enlarge_word (l : ∀ a, List (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ht : PermList Γ (fun a => (t a).map (v a).act))
    (hl : PermList Γ (fun a => (l a).map (v a).act)) :
    PermList Γ (fun a => (enlarge (v a).D (s a) (t a) (l a)).map (v a).act) := by
  let k := fun a => (l a).length
  let r := fun a i => enlarge (v a).D (s a) (t a) ((l a).take i)
  let w := fun a i => (Codec.permutation (v a).n).list.put ((r a i).map (v a).act)
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  let u := fun z : Σ a, Fin (k a) => v z.1
  have old : PermList Δ (fun z => (r z.1 z.2.val).map (u z).act) := Word.input Δ none
  have size : Num Δ (fun z => (u z).n) :=
    (hn.liftFin k).pull id some (fun _ _ => rfl)
  have gen : PermList Δ (fun z => (s z.1).map (u z).act) :=
    Word.pull (hs.liftFin k) id some (fun _ _ => rfl)
  have entry : Scan.Table Δ (fun z => (u z).act ((l z.1).get z.2)) :=
    Word.pull (Probe.read v l hn hl) id some (fun _ _ => rfl)
  have step : Word Δ (fun z => w z.1 (z.2.val + 1)) := by
    apply Word.congr (next_word u (fun z => s z.1) (fun z => r z.1 z.2.val)
      (fun z => (l z.1).get z.2) size gen old entry)
    intro z
    simp only [w,r,u,List.take_succ_eq_append_getElem z.2.isLt,enlarge_snoc,List.get_eq_getElem]
  have count := Probe.length v l hl
  have cap := Probe.space_num hn ((Probe.length v t ht).add count)
  apply Word.congr (Word.iterateFin (v := w) ht count step cap ?_)
  · intro a
    simp only [w,r,List.take_length]
  · intro a i _
    apply Probe.list_size
    rw [List.length_map]
    apply (GI.Tables.Fixed.Recognition.length _ _ _ _).trans
    rw [List.length_take]
    exact Nat.add_le_add_left (min_le_right _ _) _

end GI.RAM.First.Affine.Chart.Locate.Subgroup
