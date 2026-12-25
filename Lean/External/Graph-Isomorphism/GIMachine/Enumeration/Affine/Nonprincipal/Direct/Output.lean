module

public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Output
public import GIReduce.Vector.Homogeneous.Enumeration.Nonprincipal
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Exact RAM output for one direct projected local solve
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct

open Formula Image GI.Faithful GI.Enumeration GI.Vector.Affine GI.Tables.Bounded

variable {α : Type} {Γ : Context α} {p d m : α → ℕ}
    [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}

theorem enumerationSolve (main : GI.CFSG.Factors) (h : Seed.Input Γ (M := M) u x w)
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
  have exact_list (a : α) : representatives (ρ a) (v a) (s a) (workScale (d a) ^ 20282) =
      some (L a) := by
    cases hrep : representatives (ρ a) (v a) (s a) (workScale (d a) ^ 20282) with
    | none =>
      exact False.elim ((Orbit.overflow _ _ _ hrep).not_ge
        ((w a).enumeration_image (i a) main (hs a) (hn a)))
    | some l =>
      exact congrArg some (representatives_unique hrep
        (reps_eq (w := w a) (i := i a) (hs a) (hn a) (v a)))
  have b := read (Γ := Γ) (G := G) (X := X) (ρ := ρ) (v := v) (t := t)
    (f := f) (k := k) s L h.degree hC (Cap.fixed_power hw 20282) hg hc hm ht exact_list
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
