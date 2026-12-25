module

public import GIMachine.Quartic.Solvable.Cut.Project
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows

@[expose] public section

/-!
# The complete quotient input

Projection commutes with the action of each generator. Thus the
matrix on the quotient is obtained by reducing every action row by
the same cut. The displacement rows and target use that reduction too.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula

theorem Frame.upper_images (F : Frame) (C : F.N.Cut) (g : F.N.G) :
    (F.upper C).images g = (F.images g).map C.U.mkQ := by
  change (F.N.coords.gens.map C.U.mkQ).map ((F.upper C).N.action.act g) =
    (F.N.coords.gens.map (F.N.action.act g)).map C.U.mkQ
  erw [List.map_map,List.map_map]
  rfl

variable {α : Type} {Γ : Context α}

theorem Data.upper {F : α → Frame} (h : Data Γ F) (C : ∀ a, (F a).N.Cut)
    (hc : Word Γ (fun a => (F a).rows (C a).rows)) :
    Data Γ (fun a => (F a).upper (C a)) := by
  refine ⟨h.prime,h.degree,h.width.congr ?_,h.gens,
    h.project C hc (fun a => (F a).N.coords.gens) h.basis,?_⟩
  · intro a
    exact ((F a).N.coords.cut_lengths (C a).rows).2.2.2.symm
  · let k := fun a => (F a).N.gens.length
    let g := fun t : Σ a, Fin (k a) => (F t.1).N.gens.get t.2
    let U := fun a => (F a).upper (C a)
    have hw := (h.liftFin k).actionAt Sigma.snd (Num.finIndex Γ k)
    have hu := (h.liftFin k).project (fun t => C t.1) (hc.liftFin k)
      (fun t => (F t.1).images (g t)) hw
    refine Affine.collect Codec.nat.list.list (fun a => (F a).N.gens)
      (fun a w => ((U a).images w).map (U a).values) h.count ?_
    exact hu.congr fun t => congrArg (U t.1).rows
      ((F t.1).upper_images (C t.1) (g t)).symm

theorem Input.quotient {X : α → Job} (h : Input Γ X) (C : ∀ a, (X a).N.Cut)
    (hc : Word Γ (fun a => (X a).rows (C a).rows)) :
    Input Γ (fun a => (X a).quotient (C a)) := by
  refine ⟨h.toData.upper C hc,?_,h.toData.projectRow C hc (fun a => (X a).x.target) h.goal⟩
  apply (h.toData.project C hc (fun a => (X a).N.gens.map (X a).x.f) h.offsets).congr
  intro a
  erw [List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Solvable
