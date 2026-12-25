module

public import GIMachine.First.Atom.Strong.Search
public import GIMachine.First.Atom.Strong.Failure
public import GIMachine.First.Atom.Strip

@[expose] public section

/-!
# Finding the first missing orbit image

Stripping through each shorter prefix supplies a candidate at every
position. The first failed image test is the exact recursive residual.
A second ordered search performs the same operation on an arbitrary
list of Schreier candidates.
-/

namespace GI.RAM.First.Atom.Strong

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (xs : ∀ a, List (v a).X)

theorem attempt_list (g : ∀ a, (v a).G) (i : ∀ a, Fin (xs a).length)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hg : Scan.Table Γ (fun a => (v a).act (g a)))
    (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => (attempt (v a) (s a) (xs a) (g a) (i a)).toList.map (v a).act) := by
  let ps := fun a => (xs a).take (i a).val
  have hp := Pointwise.take_word v xs _ hx hi
  have hl := Pointwise.fixMany v s ps hn hs hp
  have hr := Strip.strip v s ps g hn hs hp hg
  exact failure_list v (fun a => Sift.fixMany (v a).D.ρ (ps a) (s a))
    (fun a => (xs a).get (i a))
    (fun a => Sift.strip (v a).D.ρ (ps a) (s a) (g a)) hn hl
      (Pointwise.get_num v xs i hx hi) hr

theorem missing (g : ∀ a, (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    PermList Γ (fun a => (Sift.missing (v a).D.ρ (xs a) (s a) (g a)).toList.map (v a).act) := by
  let m := fun a => (xs a).length
  have entry := attempt_list (fun z : Σ a, Fin (m a) => v z.1)
    (fun z => s z.1) (fun z => xs z.1) (fun z => g z.1) Sigma.snd
    (hn.liftFin m) (hs.liftFin m) (hx.liftFin m) (hg.liftFin m) (Num.finIndex Γ m)
  have h := searchFin (m := m) v (fun a => attempt (v a) (s a) (xs a) (g a)) hn
    (Pointwise.count_num v xs hx) entry
  apply Word.congr h
  intro a
  simp only [m, missing_eq]

theorem scan (l : ∀ a, List (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hl : PermList Γ (fun a => (l a).map (v a).act)) :
    PermList Γ (fun a => (Sift.scan (v a).D.ρ (xs a) (s a) (l a)).toList.map (v a).act) := by
  let m := fun a => (l a).length
  have entry := missing (fun z : Σ a, Fin (m a) => v z.1)
    (fun z => s z.1) (fun z => xs z.1) (fun z => (l z.1).get z.2)
    (hn.liftFin m) (hs.liftFin m) (hx.liftFin m) (Probe.read v l hn hl)
  exact search v l (fun a => Sift.missing (v a).D.ρ (xs a) (s a)) hn
    (Probe.length v l hl) entry

end GI.RAM.First.Atom.Strong
