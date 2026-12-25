module

public import GIMachine.Quartic.Solvable.Join.Rules
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Range
public import GIMachine.Quartic.Affine.Nonprincipal.Shorten

@[expose] public section

/-!
# Returning from the residual problem

The frame in the restore command contains the residual input. Its
trailer stores just the point degree and one ambient permutation.
The return formula shifts the representative on the right, then
shortens the lifted generators in the original numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control.Join

open Derivation Formula Image GI.FiniteAlgebra.Transport

open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α}

theorem header {u : α → ℕ} {w : α → Bits}
    (h : Word Γ (fun a => Codec.nat.put (u a) ++ w a)) : Num Γ u ∧ Word Γ w :=
  ⟨h.headField.congr fun _ => field_zero _ _,
    (h.afterFields (Num.const Γ 1)).congr fun _ => Restrict.after_one _ _⟩

theorem read_return (q : α → Return)
    (h : Word Γ (fun a => restore (q a).F (q a).b.rep (q a).low)) :
    Word Γ (fun a => (q a).low) ∧ Num Γ (fun a => (q a).F.n) ∧
      Scan.Table Γ (fun a => (q a).F.act (q a).b.rep) := by
  unfold restore at h
  obtain ⟨low,tail⟩ := Fields.split h
  exact ⟨low,header tail⟩

theorem correct_return (q : α → Return)
    (h : Word Γ (fun a => restore (q a).F (q a).b.rep (q a).low))
    (z : Word Γ (fun a => reply ((q a).F.restrict (q a).b.generators).act (q a).z)) :
    Word Γ (fun a => done (shifted (q a).F (q a).b (q a).z)) := by
  obtain ⟨_,hn,hw⟩ := read_return q h
  have hz := Solvable.shift (G := fun a => (q a).F.N.G)
    (H := fun a => listGroup (q a).b.generators) (fun a => (q a).F.act)
    (fun a => (listGroup (q a).b.generators).subtype) (fun a => (q a).b.rep)
    (fun a => (q a).z) hn hw z
  have hs := Affine.Nonprincipal.shorten (fun a => (q a).F.view)
    (fun a => GI.FiniteAlgebra.Dispatch.Result.shift (listGroup (q a).b.generators).subtype
      (q a).b.rep (q a).z) hn hz
  exact (Word.const Γ (Codec.nat.put 0)).append hs

theorem runs : Runs accept := by
  refine runs_of_range (fun a : Return => link a.F a.b a.low a.z) ?_ ?_
  · intro α Γ q h
    exact (Word.bit Γ true).append (read_return q h).1
  · intro α Γ q l he h z
    have hl : l = fun a =>
        (⟨(q a).low,reply ((q a).F.restrict (q a).b.generators).act (q a).z,
          done (shifted (q a).F (q a).b (q a).z)⟩ : Link) := by
      funext a
      exact (Option.some.inj (he a)).symm
    subst l
    exact correct_return q h z

end GI.RAM.First.Quartic.Inflation.Solvable.Control.Join
