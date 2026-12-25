module

public import GIMachine.First.Affine.Chart.Locate.Support
public import GIMachine.First.Atom.Grow.Closure
public import GIMachine.First.Atom.Probe.Lists
public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# Derived subgroups in the original permutation action

Each pass forms commutators of the current generators and takes their
normal closure using the unchanged ambient list. Compression bounds the
current list by the square of the action degree, including at step zero.
-/

namespace GI.RAM.First.Affine.Chart.Locate.Subgroup

open Formula Image Atom

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)

theorem derived_word (k : α → ℕ)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act)) (hk : Num Γ k) :
    PermList Γ (fun a => (NormalList.derived (v a).D.ρ (v a).D.points (s a) (k a)).map
      (v a).act) := by
  let l := fun a => NormalList.derived (v a).D.ρ (v a).D.points (s a)
  let w := fun a i => (Codec.permutation (v a).n).list.put ((l a i).map (v a).act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have old : PermList Δ (fun z => (l z.1 z.2).map (v z.1).act) := Word.input Δ none
  have gen : PermList Δ (fun z => (s z.1).map (v z.1).act) :=
    Word.pull hs Prod.fst some (fun _ _ => rfl)
  have size : Num Δ (fun z => (v z.1).n) := hn.pull Prod.fst some (fun _ _ => rfl)
  have step : Word Δ (fun z => w z.1 (z.2 + 1)) := by
    apply Word.congr (Grow.bracket_word gen old size)
    intro z
    exact congrArg (Codec.permutation _).list.put
      (Grow.bracket_map (v z.1).D (v z.1).act (v z.1).faithful (v z.1).size
        (s z.1) (l z.1 z.2)).symm
  refine Word.iterate (v := w) (Probe.short v s hn hs) hk step
    (Probe.space_num hn (hn.mul hn)) ?_
  intro a i _
  apply Probe.list_size
  rw [List.length_map,← (v a).size,← Nat.card_eq_fintype_card]
  exact NormalList.derived_length _ _ _ (v a).D.faithful (v a).D.covers i

theorem stableComputer : StableComputer := by
  intro α Γ v s _ hn hs
  apply derived_word v s _ hn hs
  exact (hn.mul hn).congr fun a => by rw [(v a).size,pow_two]

end GI.RAM.First.Affine.Chart.Locate.Subgroup
