module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Endpoints

@[expose] public section

/-!
# Quotient by a visible invariant row space

The window of an endomorphism problem need not be a nonzero proper
cut. We therefore factor out an arbitrary stable row span. The quotient
tests still read the original tests on each normal form.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra

structure Factor (F : Solvable.Frame) where
  rows : List F.N.V
  stable : F.N.action.Stable (rowSpan (ZMod F.p) rows)

namespace Factor

variable {F : Solvable.Frame} (C : Factor F)

abbrev U := rowSpan (ZMod F.p) C.rows

def space : Solvable.Frame :=
  let _ := Finite.of_surjective C.U.mkQ C.U.mkQ_surjective
  let N := F.N.changeVia (F.N.action.quotient C.U C.stable) (F.N.coords.outside C.rows)
    (F.N.action.factors_solvable F.N.solvable _ (F.N.action.factors_quotient C.U C.stable))
  { F with N := N }

theorem upper_values (v : F.N.V) :
    (C.space).values (C.U.mkQ v) =
      F.values (FiniteAlgebra.reduceRows C.rows F.N.coords.tests v) := by
  change Elimination.values (F.N.coords.outside C.rows).tests (C.U.mkQ v) = _
  rw [Elimination.values,Coordinates.outside,List.map_map]
  rfl

theorem upper_rows (xs : List F.N.V) :
    (C.space).rows (xs.map C.U.mkQ) =
      Elimination.rows (Elimination.residualTests F.N.coords C.rows) xs := by
  rw [Elimination.residual_table]
  change Codec.nat.list.list.put ((xs.map C.U.mkQ).map (C.space).values) =
    Codec.nat.list.list.put ((xs.map _).map F.values)
  erw [List.map_map,List.map_map]
  exact congrArg Codec.nat.list.list.put (List.map_congr_left fun v _ => C.upper_values v)

theorem upper_images (g : F.N.G) :
    (C.space).images g = (F.images g).map C.U.mkQ := by
  change (F.N.coords.gens.map C.U.mkQ).map ((C.space).N.action.act g) =
    (F.N.coords.gens.map (F.N.action.act g)).map C.U.mkQ
  erw [List.map_map,List.map_map]
  rfl

end Factor

namespace Factor

variable {α : Type} {Γ : Formula.Context α} {F : α → Solvable.Frame}

variable (h : Solvable.Data Γ F) (C : ∀ a, Factor (F a))
    (hc : Word Γ (fun a => (F a).rows (C a).rows))

include h hc

theorem project (xs : ∀ a, List (F a).N.V)
    (hx : Word Γ (fun a => (F a).rows (xs a))) :
    Word Γ (fun a => ((C a).space).rows ((xs a).map (C a).U.mkQ)) := by
  apply (Elimination.residual (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (fun a => (F a).N.coords) xs (fun a => (C a).rows) h.prime h.width hx hc).congr
  intro a
  exact ((C a).upper_rows (xs a)).symm

theorem projectRow (x : ∀ a, (F a).N.V)
    (hx : Word Γ (fun a => (F a).row (x a))) :
    Word Γ (fun a => ((C a).space).row ((C a).U.mkQ (x a))) := by
  apply (Elimination.reduceRows (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (fun a => (F a).N.coords.tests) (fun a => (C a).rows) x h.prime h.width hc hx).congr
  intro a
  exact congrArg Codec.nat.list.put ((C a).upper_values (x a)).symm

theorem visible :
    Solvable.Data Γ (fun a => (C a).space) := by
  refine ⟨h.prime,h.degree,h.width.congr ?_,h.gens,
    project h C hc (fun a => (F a).N.coords.gens) h.basis,?_⟩
  · intro a
    exact ((F a).N.coords.cut_lengths (C a).rows).2.2.2.symm
  · let k := fun a => (F a).N.gens.length
    let g := fun t : Σ a, Fin (k a) => (F t.1).N.gens.get t.2
    let U := fun a => (C a).space
    have hw := (h.liftFin k).actionAt Sigma.snd (Num.finIndex Γ k)
    have hu := project (h.liftFin k) (fun t => C t.1) (hc.liftFin k)
      (fun t => (F t.1).images (g t)) hw
    refine Affine.collect Codec.nat.list.list (fun a => (F a).N.gens)
      (fun a w => ((U a).images w).map (U a).values) h.count ?_
    exact hu.congr fun t => congrArg (U t.1).rows
      ((C t.1).upper_images (g t)).symm

end Factor

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
