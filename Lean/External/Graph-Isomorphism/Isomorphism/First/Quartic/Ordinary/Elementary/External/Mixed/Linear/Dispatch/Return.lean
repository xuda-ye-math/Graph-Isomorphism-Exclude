module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Division

@[expose] public section

/-!
# Combining the upper answer with the saved representative

The output of the second recursive call is shifted to the original
group. A nonempty shifted reply supplies the full endpoint coset to
the affine computation. After this computation, the returned list
is shortened on the original ordered permutation domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation Formula Image GI.FiniteAlgebra.Transport
open GI.FiniteAlgebra.Dispatch (Result)
open GI.RAM.Quartic.Aligned.Common
open Solvable.Control (runs_of_range leave)

variable {α : Type} {Γ : Formula.Context α}

theorem read_return (q : α → Second)
    (h : Word Γ (fun i => (q i).input)) :
    Word Γ (fun i => (q i).high) ∧ Input Γ (fun i => (q i).X) ∧
      Word Γ (fun i => (q i).X.rows (q i).C.rows) ∧
      Scan.Table Γ (fun i => (q i).X.act (q i).b.rep) := by
  unfold Second.input restore at h
  obtain ⟨high,h⟩ := Fields.split h
  obtain ⟨packet,h⟩ := Fields.split h
  obtain ⟨cut,w⟩ := Fields.split h
  exact ⟨high,Input.read packet,cut,w⟩

theorem failure (X : Job) (C : X.N.Cut) (u : Option (GeneratorCoset X.N.G))
    (ok : answers u = X.request.endpoints C) (e : u = none) :
    close X C u ok = none := by
  subst u
  rfl

theorem success (X : Job) (C : X.N.Cut) (u : Option (GeneratorCoset X.N.G))
    (ok : answers u = X.request.endpoints C) (b : GeneratorCoset X.N.G)
    (hb : b.solutions = X.request.endpoints C) (e : u = some b) :
    close X C u ok = X.finish C b hb := by
  subst u
  rfl

theorem close_word (q : α → Second)
    (h : Input Γ (fun i => (q i).X)) (hc : Word Γ (fun i => (q i).X.rows (q i).C.rows))
    (hz : Word Γ (fun i => reply (q i).X.act (q i).shifted)) :
    Word Γ (fun i => reply (q i).X.act (q i).answer) := by
  have test := absent (fun i => (q i).X.act) (fun i => (q i).shifted) hz
  refine cases_word test ?_ ?_
  · apply (Word.bit _ false).congr
    intro i
    exact congrArg (reply (q i.val).X.act)
      (failure _ _ _ (q i.val).ok i.property).symm
  · let e := @Subtype.val α (fun i => (q i).shifted ≠ none)
    let t := q ∘ e
    choose b he using fun i : {i // (q i).shifted ≠ none} =>
      Option.ne_none_iff_exists'.mp i.property
    have hb : ∀ i, (b i).solutions = (t i).X.request.endpoints (t i).C := by
      intro i
      have heq := (t i).ok
      change answers (q i.val).shifted = _ at heq
      rw [he i] at heq
      exact heq
    have resp : Word (Γ.reindex e) (fun i => reply (t i).X.act (some (b i))) :=
      (hz.reindex e).congr (fun i => congrArg (reply (t i).X.act) (he i))
    exact ((h.reindex e).finish (fun i => (t i).C) (hc.reindex e) b hb resp).congr
      (fun i => congrArg (reply (t i).X.act)
        (success _ _ _ (t i).ok (b i) (hb i) (he i)).symm)

theorem correct_return (q : α → Second)
    (h : Word Γ (fun i => (q i).input)) (z : Word Γ (fun i => (q i).response)) :
    Word Γ (fun i => done (q i).output) := by
  obtain ⟨_,k,hc,hw⟩ := read_return q h
  have hz := Solvable.shift (G := fun i => (q i).X.N.G)
    (H := fun i => listGroup (q i).b.generators) (fun i => (q i).X.act)
    (fun i => (listGroup (q i).b.generators).subtype) (fun i => (q i).b.rep)
    (fun i => (q i).z) k.degree hw z
  have hs := Affine.Nonprincipal.shorten (fun i => (q i).X.view)
    (fun i => (q i).answer) k.degree (close_word q k hc hz)
  exact (Num.const Γ 0).put.append hs

theorem runs : Runs accept := by
  refine runs_of_range Second.rule ?_ ?_
  · intro α Γ q h
    exact (Word.bit Γ true).append (read_return q h).1
  · intro α Γ q l he h z
    have hl : l = fun i => (q i).link := funext (fun i => (Option.some.inj (he i)).symm)
    subst l
    exact correct_return q h z

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split
