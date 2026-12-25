module

public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Pack
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Read
public import GIMachine.Quartic.Affine.Seed.Input

@[expose] public section

/-!
# Exact RAM output for one direct projected local solve

The two input lists use the same local generators in the same order.
The orbit computations only use tests in the original carrier. The
returned tag agrees literally with the compressed chart representative
and generator list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct

open Formula Image GI.Faithful GI.Quartic GI.Vector.Affine

variable {α : Type} {Γ : Context α} {p d m : α → ℕ}
    [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}

theorem solve (h : Seed.Input Γ (M := M) u x w)
    (i : ∀ a, (w a).Index) (C : ∀ a, (w a).Chart (i a))
    (v t : ∀ a, (w a).system.Component (i a)) (hs : ∀ a, (M a).action.Simple)
    (hn : ∀ a, ¬ Principal (M a).action (x a).f)
    (hw : Num Γ (fun a => workScale (d a))) (hC : Num Γ (fun a => (C a).n))
    (hg : PermList Γ (fun a => ((w a).localGens (i a)).map
      ((u a).comp ((w a).labels.stabilizer (i a)).subtype)))
    (hc : PermList Γ (fun a => ((w a).localGens (i a)).map (C a).map))
    (hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun a => (w a).localAction (i a)) v
      (fun a => (u a).comp ((w a).labels.stabilizer (i a)).subtype))
    (ht : Hits Γ (fun a => (w a).localAction (i a)) v t
      (fun a => (u a).comp ((w a).labels.stabilizer (i a)).subtype)) :
    Word Γ (fun a => Meet.tag (((C a).directSolve (hs a) (hn a) (v a) (t a)).answer)) := by
  let G := fun a => ↥((w a).labels.stabilizer (i a))
  let X := fun a => (w a).system.Component (i a)
  let ρ := fun a => (w a).localAction (i a)
  let f := fun a => (u a).comp ((w a).labels.stabilizer (i a)).subtype
  let k := fun a => (C a).map
  let s := fun a => (w a).localGens (i a)
  let L := fun a => reps (w a) (i a) (hs a) (hn a) (v a)
  let _ : ∀ a, DecidableEq (X a) := fun a => (w a).componentEq (i a)
  have b := read (Γ := Γ) (G := G) (X := X) (ρ := ρ) (v := v) (t := t)
    (f := f) (k := k) s L h.degree hC hw hg hc hm ht
    (fun a => reps_eq (w := w a) (i := i a) (hs a) (hn a) (v a))
  let l := fun a => (Sift.schreierList (ρ a) (v a) (s a) (L a)).map (k a)
  let r := fun a => ((L a).find? (fun g => decide ((ρ a).act (v a) g = t a))).map (k a)
  have hr : PermList Γ (fun a => (r a).toList) := by
    apply Word.congr b.2
    intro a
    simp only [r,Option.toList_map]
    rfl
  apply (pack l r hC b.1 hr).congr
  intro a
  exact congrArg Meet.tag (answer_eq (C a) (hs a) (hn a) (v a) (t a)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct
