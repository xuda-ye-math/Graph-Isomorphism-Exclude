module

public import GIMachine.First.Atom.Strong.Repair

@[expose] public section

/-!
# Exact strong generators on the numbered domain

The program executes the specified number of rebuild tests. The
visible lists include repeated generators and use the original order
of the base points. Neither base separation nor a length promise on
the input list is required by the execution theorem.
-/

namespace GI.RAM.First.Atom.Strong

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (xs : ∀ a, List (v a).X)

theorem rebuild (b : α → ℕ) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hb : Num Γ b) :
    PermList Γ (fun a => (Sift.rebuild (v a).D.ρ (xs a) (b a) (s a)).map (v a).act) := by
  let r := fun a => rounds (v a) (xs a) (s a)
  let w := fun a j => (Codec.permutation (v a).n).list.put ((r a j).map (v a).act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have limit := Probe.space_num hn ((Probe.length v s hs).add hb)
  suffices h : Word Γ (fun a => w a (b a)) by
    apply h.congr
    intro a
    simp only [w, r, rounds_eq]
  refine Word.iterate (v := w) hs hb ?_ limit (fun a _ he => rounds_bound _ _ _ he)
  let u := fun z : α × ℕ => v z.1
  let t := fun z : α × ℕ => r z.1 z.2
  have hn' : Num Δ (fun z => (u z).n) := hn.pull Prod.fst some (fun _ _ => rfl)
  have hx' : Word Δ (fun z => Codec.nat.list.put
      ((xs z.1).map fun x => ((u z).e x).val)) :=
    hx.pull Prod.fst some (fun _ _ => rfl)
  have hs' : PermList Δ (fun z => (t z).map (u z).act) := Word.input Δ none
  apply Word.congr (step_list u t (fun z => xs z.1) hn' hs' hx')
  intro z
  simp only [u, t, w, r, rounds, Function.iterate_succ_apply']

theorem strongList (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val))) :
    PermList Γ (fun a => (Sift.strongList (v a).D.ρ (xs a) (s a)).map (v a).act) :=
  rebuild v s xs (fun a => (xs a).length * Fintype.card (v a).X + 1) hn hs hx
    (((Pointwise.count_num v xs hx).mul (hn.congr (fun a => (v a).size.symm))).add (Num.const _ 1))

end GI.RAM.First.Atom.Strong

