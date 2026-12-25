module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Restrict

@[expose] public section

/-!
# The frame on the invariant subspace

Restriction uses the original coordinate tests. To form each matrix,
apply the parent action to the supplied spanning rows of the cut.
No basis choice or removal of repeated rows is needed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula GI.RAM.Quartic GI.FiniteAlgebra

namespace Frame

variable (F : Frame) (C : F.N.Cut)

theorem lower_values (v : C.U) :
    (F.lower C).values v = F.values v.val := by
  change Elimination.values (F.N.coords.inside C.rows).tests v = _
  rw [Elimination.values,Coordinates.inside,List.map_map]
  rfl

theorem lower_rows (xs : List C.U) :
    (F.lower C).rows xs = F.rows (xs.map C.U.subtype) := by
  change Codec.nat.list.list.put (xs.map (fun x => (F.lower C).values x)) =
    Codec.nat.list.list.put ((xs.map C.U.subtype).map F.values)
  rw [List.map_map]
  exact congrArg Codec.nat.list.list.put (List.map_congr_left fun v _ => F.lower_values C v)

theorem lower_basis :
    (F.lower C).rows (F.lower C).N.coords.gens = F.rows C.rows := by
  have h := F.lower_rows C (Coordinates.innerRows C.rows C.U le_rfl)
  rw [Coordinates.innerRows_map] at h
  exact h

theorem lower_images (g : F.N.G) :
    (F.lower C).rows ((F.lower C).images g) = F.rows (C.rows.map (F.N.action.act g)) := by
  let rs := Coordinates.innerRows C.rows C.U le_rfl
  let f : C.U → C.U := (F.lower C).N.action.act g
  have h : (rs.map f).map C.U.subtype = C.rows.map (F.N.action.act g) := by
    rw [List.map_map]
    have h' := congrArg (List.map (F.N.action.act g)) (Coordinates.innerRows_map C.rows C.U le_rfl)
    rw [List.map_map] at h'
    exact h'
  exact (F.lower_rows C (rs.map f)).trans (congrArg F.rows h)

end Frame

variable {α : Type} {Γ : Context α} {F : α → Frame}

theorem Data.applyRows (h : Data Γ F) (ev : Evaluates)
    (g : ∀ a, (F a).N.G) (hg : Scan.Table Γ (fun a => (F a).act (g a)))
    (xs : ∀ a, List (F a).N.V) (hx : Word Γ (fun a => (F a).rows (xs a))) :
    Word Γ (fun a => (F a).rows ((xs a).map ((F a).N.action.act (g a)))) := by
  let k := fun a => (xs a).length
  have hv := Elimination.all_rows (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (cs := fun a => (F a).N.coords.tests) (xs := xs) h.width hx
  have hw := ev.apply (h.liftFin k) (fun t => g t.1) (hg.liftFin k)
    (fun t => (xs t.1).get t.2) hv
  have hk := Elimination.count (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (cs := fun a => (F a).N.coords.tests) (xs := xs) hx
  exact Elimination.map_rows (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (cs := fun a => (F a).N.coords.tests) (l := xs)
    (fun a => (F a).N.action.act (g a)) hk hw

theorem Data.lower (h : Data Γ F) (ev : Evaluates) (C : ∀ a, (F a).N.Cut)
    (hc : Word Γ (fun a => (F a).rows (C a).rows)) :
    Data Γ (fun a => (F a).lower (C a)) := by
  refine ⟨h.prime,h.degree,h.width.congr ?_,h.gens,
    hc.congr (fun a => ((F a).lower_basis (C a)).symm),?_⟩
  · intro a
    exact ((F a).N.coords.cut_lengths (C a).rows).2.2.1.symm
  · let k := fun a => (F a).N.gens.length
    let g := fun t : Σ a, Fin (k a) => (F t.1).N.gens.get t.2
    let L := fun a => (F a).lower (C a)
    have ht := (h.liftFin k).generatorAt Sigma.snd (Num.finIndex Γ k)
    have hw := (h.liftFin k).applyRows ev g ht (fun t => (C t.1).rows) (hc.liftFin k)
    refine Affine.collect Codec.nat.list.list (fun a => (F a).N.gens)
      (fun a w => ((L a).images w).map (L a).values) h.count ?_
    exact hw.congr fun t => ((F t.1).lower_images (C t.1) (g t)).symm

end GI.RAM.First.Quartic.Inflation.Solvable
