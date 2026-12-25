module

public import GIMachine.First.Atom.Strong.Missing
public import GIMachine.First.Atom.Strong.Rebuild

@[expose] public section

/-!
# Finding and inserting a single repair

Every level is computed from the original list filtered to fix the
preceding points. Uncompressed Schreier candidates are used only at
that level. They are never passed as the next generator list.
-/

namespace GI.RAM.First.Atom.Strong

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (xs : ∀ a, List (v a).X)

theorem test_list (i : ∀ a, Fin (xs a).length)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => (test (v a) (s a) (xs a) (i a)).toList.map (v a).act) := by
  let ps := fun a => (xs a).take (i a).val
  let x := fun a => (xs a).get (i a)
  let l := fun a => Sift.fixMany (v a).D.ρ (ps a) (s a)
  have hp := Pointwise.take_word v xs _ hx hi
  have hl := Pointwise.fixMany v s ps hn hs hp
  have he := Pointwise.get_num v xs i hx hi
  have tail := Pointwise.drop_word v xs _ hx (hi.add (Num.const _ 1))
  exact scan v (fun a => Sift.fixing (v a).D.ρ (x a) (l a))
    (fun a => (xs a).drop ((i a).val+1))
    (fun a => Sift.stabilizerList (v a).D.ρ (x a) (l a)) hn
    (Pointwise.fixing v l x hn hl he) tail (Probe.stabilizer v l x hn hl he)

theorem repair (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val))) :
    PermList Γ (fun a => (Sift.repair (v a).D.ρ (xs a) (s a)).toList.map (v a).act) := by
  let m := fun a => (xs a).length
  have entry := test_list (fun z : Σ a, Fin (m a) => v z.1)
    (fun z => s z.1) (fun z => xs z.1) Sigma.snd
    (hn.liftFin m) (hs.liftFin m) (hx.liftFin m) (Num.finIndex Γ m)
  have h := searchFin (m := m) v (fun a => test (v a) (s a) (xs a)) hn
    (Pointwise.count_num v xs hx) entry
  apply Word.congr h
  intro a
  simp only [m, repair_eq]

theorem step_list (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val))) :
    PermList Γ (fun a => (step (v a) (xs a) (s a)).map (v a).act) := by
  apply Word.congr ((repair v s xs hn hs hx).append hs)
  intro a
  simp only [step, List.map_append]

end GI.RAM.First.Atom.Strong

