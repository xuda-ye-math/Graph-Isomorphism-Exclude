module

public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Columns
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Stages

@[expose] public section

/-!
# First successful orbit representative and ordered Schreier generators

The two outputs are computed in the smaller permutation chart. The
representative list is either empty or a singleton. The generator list
is shared across all targets and need not yet be compressed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct

open Formula Image Atom GI.Faithful GI.Tables.Bounded
open GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {m n c : α → ℕ}
    {G X : α → Type} [∀ a, Group (G a)] [∀ a, DecidableEq (X a)]
    {ρ : ∀ a, RightAction (G a) (X a)} {v t : ∀ a, X a}
    {f : ∀ a, G a →* Perm (m a)} {k : ∀ a, G a →* Perm (n a)}

theorem selected (L : ∀ a, List (G a)) (hm : Num Γ m)
    (hl : PermList Γ (fun a => (L a).map (f a)))
    (ht : Hits Γ ρ v t f) :
    PermList Γ (fun a => ((L a).find? (fun g =>
      decide ((ρ a).act (v a) g = t a))).toList.map (f a)) := by
  let l := fun a => (L a).length
  let Q := fun a g => (ρ a).act (v a) g = t a
  have len := Probe.count (f := fun a => f a) (l := L) hl
  have entry := Probe.entries (f := fun a => f a) (l := L) hl hm
  have test := ht (Γ.bindFin l) Sigma.fst some (fun _ _ => rfl)
    (fun z => (L z.1).get z.2) entry
  have keep := Probe.singleIf (p := fun z => Q z.1 ((L z.1).get z.2)) entry test
  have all := Probe.collect (l := L) (fun a g => if Q a g then [f a g] else []) len keep
  apply Word.congr (Probe.first all hm)
  intro a
  have he := Probe.filter_eq (f a) (L a) (fun g => decide (Q a g))
  simp only [decide_eq_true_eq] at he
  dsimp only
  rw [← he, List.head?_map,List.head?_filter]
  change (Codec.permutation _).list.put ((List.find? (fun g => decide (Q a g)) (L a)).map
    (f a)).toList = (Codec.permutation _).list.put
      ((List.find? (fun g => decide (Q a g)) (L a)).toList.map (f a))
  cases List.find? (fun g => decide (Q a g)) (L a) <;> rfl

theorem read (s L : ∀ a, List (G a)) (hm : Num Γ m) (hn : Num Γ n) (hc : Num Γ c)
    (hf : PermList Γ (fun a => (s a).map (f a)))
    (hk : PermList Γ (fun a => (s a).map (k a)))
    (he : Seed.Matches Γ ρ v f) (ht : Hits Γ ρ v t f)
    (hr : ∀ a, representatives (ρ a) (v a) (s a) (c a) = some (L a)) :
    PermList Γ (fun a => (Sift.schreierList (ρ a) (v a) (s a) (L a)).map (k a)) ∧
    PermList Γ (fun a => ((L a).find? (fun g =>
      decide ((ρ a).act (v a) g = t a))).toList.map (k a)) := by
  let z := fun a => pair (f a) (k a)
  have hg := join (f := f) (k := k) s hm hn hf hk
  have hj : Seed.Matches Γ ρ v z := jointMatches k hm he
  have hl := orbit (ρ := ρ) (v := v) (f := z) s L (hm.add hn) hc hg hj hr
  have hs := LabelScheme.Schreier.list (ρ := ρ) (x := v) (f := z) hj (hm.add hn) L hl s hg
  have hp := selected (ρ := ρ) (v := v) (t := t) (f := z) L (hm.add hn) hl (target k hm ht)
  exact ⟨second (f := f) (k := k) _ hm hn hs,second (f := f) (k := k) _ hm hn hp⟩

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct
