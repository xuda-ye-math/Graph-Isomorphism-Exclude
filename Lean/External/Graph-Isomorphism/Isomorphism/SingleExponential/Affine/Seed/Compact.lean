module

public import GIReduce.Vector.Affine.SingleExponential.Service
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Output

@[expose] public section

/-!
# Bounded local orbit in a regular chart

The affine image is bounded by the automorphism group of the small
factor. Every orbit search therefore succeeds with twice the cutoff.
The same successful orbit is used for the Schreier list and the first
matching representative, before the final compression.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Quartic

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0} p P d} {x : Job M}
    {w : x.Seed} {i : w.Index} (C : w.Chart i)
    (hs : M.action.Simple) (hn : ¬ Principal M.action x.f) (v t : w.system.Component i)

theorem bounded_eq {a : ℕ} (aut : GI.Simple.ExceptionalAut.{0} d a)
    (ht : w.order i ≤ Job.Seed.cap d a) :
    letI := w.componentEq i
    let R := w.boundedReps i aut hs hn ht v
    let l := Sift.schreierList (w.localAction i) v (w.localGens i) R
    let r := R.find? (fun g => decide ((w.localAction i).act v g = t))
    (C.bounded aut hs hn ht v t).answer =
      (r.map C.map).map fun g => ⟨compressGenerators (l.map C.map),g⟩ := by
  let := w.componentEq i
  let R := w.boundedReps i aut hs hn ht v
  let l := Sift.schreierList (w.localAction i) v (w.localGens i) R
  let r := R.find? (fun g => decide ((w.localAction i).act v g = t))
  let π := RightAction.ofPerm (MonoidHom.id (Perm C.n))
  change ((r.map fun g => GeneratorCoset.mk l g).map (GeneratorCoset.project C.map)).map
      (fun z => GeneratorCoset.mk
        (compressWith (Sift.fastMember π (List.finRange C.n)) z.generators) z.rep) =
    (r.map C.map).map fun g => GeneratorCoset.mk (compressGenerators (l.map C.map)) g
  cases r with
  | none => rfl
  | some g =>
    exact congrArg (fun s => some (GeneratorCoset.mk s (C.map g))) (compress (l.map C.map))

end

variable {α : Type} {Γ : Context α} {p d m : α → ℕ}
    [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}

theorem bounded (h : Seed.Input Γ (M := M) u x w)
    (i : ∀ a, (w a).Index) (C : ∀ a, (w a).Chart (i a))
    (v t : ∀ a, (w a).system.Component (i a)) (hs : ∀ a, (M a).action.Simple)
    (hn : ∀ a, ¬ Principal (M a).action (x a).f)
    {b : ℕ} (aut : ∀ a, GI.Simple.ExceptionalAut.{0} (d a) b)
    (test : ∀ a, (w a).order (i a) ≤ Job.Seed.cap (d a) b)
    (hw : Num Γ (fun a => Job.Seed.cap (d a) b)) (hC : Num Γ (fun a => (C a).n))
    (hg : PermList Γ (fun a => ((w a).localGens (i a)).map
      ((u a).comp ((w a).labels.stabilizer (i a)).subtype)))
    (hc : PermList Γ (fun a => ((w a).localGens (i a)).map (C a).map))
    (hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun a => (w a).localAction (i a)) v
      (fun a => (u a).comp ((w a).labels.stabilizer (i a)).subtype))
    (ht : Hits Γ (fun a => (w a).localAction (i a)) v t
      (fun a => (u a).comp ((w a).labels.stabilizer (i a)).subtype)) :
    Word Γ (fun a => Meet.tag (((C a).bounded (aut a) (hs a) (hn a) (test a) (v a) (t a)).answer)) := by
  let G := fun a => ↥((w a).labels.stabilizer (i a))
  let X := fun a => (w a).system.Component (i a)
  let ρ := fun a => (w a).localAction (i a)
  let f := fun a => (u a).comp ((w a).labels.stabilizer (i a)).subtype
  let k := fun a => (C a).map
  let s := fun a => (w a).localGens (i a)
  let L := fun a => (w a).boundedReps (i a) (aut a) (hs a) (hn a) (test a) (v a)
  let _ : ∀ a, DecidableEq (X a) := fun a => (w a).componentEq (i a)
  have b := read (Γ := Γ) (G := G) (X := X) (ρ := ρ) (v := v) (t := t)
    (f := f) (k := k) s L h.degree hC ((Num.const _ 2).mul hw) hg hc hm ht
    (fun a => (w a).boundedReps_eq (i a) (aut a) (hs a) (hn a) (test a) (v a))
  let l := fun a => (Sift.schreierList (ρ a) (v a) (s a) (L a)).map (k a)
  let r := fun a => ((L a).find? (fun g => decide ((ρ a).act (v a) g = t a))).map (k a)
  have hr : PermList Γ (fun a => (r a).toList) := by
    apply Word.congr b.2
    intro a
    simp only [r,Option.toList_map]
    rfl
  apply (pack l r hC b.1 hr).congr
  intro a
  exact congrArg Meet.tag (bounded_eq (C a) (hs a) (hn a) (v a) (t a) (aut a) (test a)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct
