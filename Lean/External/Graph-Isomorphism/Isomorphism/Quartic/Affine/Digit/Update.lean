module

public import Isomorphism.Quartic.Affine.Digit.Live
public import Isomorphism.Quartic.Affine.Induced.Input

@[expose] public section

/-!
# Updating a digit after a successful short comparison

Let the reply in the current subgroup be H b. Its generators are mapped
through the inclusion and compressed in the original cover. The new target
is the old target acted on by the inverse of b. If q was the old right
multiplier, the new multiplier is b q. The absent case has its own tag and
never relies on the default representative as evidence of a solution.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.RAM.Quartic.Aligned.Common

variable {i : ℕ} {α : Type} {Γ : Context α}

namespace Witness

theorem generators_eq (z : Witness i) (b : GeneratorCoset z.T.S) :
    (z.next b).T.gens.map z.u = compressGenerators (b.generators.map z.groupAct) := by
  change (z.M.domain.reduce (b.generators.map z.T.S.subtype)).map z.u = _
  rw [Atom.Grow.reduce_map z.M.domain z.u z.view.faithful,List.map_map]
  rfl

theorem resume_eq (z : Witness i) (q : z.M.G) (r : Option (GeneratorCoset z.T.S)) :
    let b := Induced.defaultCoset r
    (if bit (r = none) = 1 then [false,false]
      else true :: (z.next b).live (b.rep.val * q)) = z.resume q r := by
  cases r with
  | none => exact ite_eq_left (bit_true rfl)
  | some b => exact ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none b))

end Witness

namespace Live

variable {z : α → Witness i} {q : ∀ a, (z a).M.G}
    (h : Live Γ (fun a => (z a).toCase) q)

include h

theorem update (b : ∀ a, GeneratorCoset (z a).T.S)
    (hg : PermList Γ (fun a => (b a).generators.map (z a).groupAct))
    (hr : Scan.Table Γ (fun a => (z a).groupAct (b a).rep)) :
    Live Γ (fun a => (z a).next (b a)) (fun a => (b a).rep.val * q a) := by
  have hm := h.basic.parent.degree
  have hrep : Scan.Table Γ (fun a => (z a).u (b a).rep.val) := hr
  have hi : Scan.Table Γ (fun a => (z a).u ((b a).rep.val⁻¹)) :=
    Word.congr (hrep.inv hm) fun a =>
      congrArg (Codec.permutation _).put (map_inv (z a).u _).symm
  have ht := h.basic.act (fun a => (b a).rep.val⁻¹) hi
    (fun a => (z a).T.target) h.basic.target
  refine ⟨?_,h.basic.parent,h.basic.recorded,h.basic.source,ht,?_,h.basic.scale⟩
  · exact Word.congr (hrep.mul h.right hm) fun a =>
      congrArg (Codec.permutation _).put (map_mul (z a).u _ _).symm
  · exact Word.congr (hg.compressed hm) fun a =>
      congrArg (Codec.permutation _).list.put ((z a).generators_eq (b a)).symm

theorem resume (r : ∀ a, Option (GeneratorCoset (z a).T.S))
    (hr : Word Γ (fun a => Solvable.reply (z a).groupAct (r a))) :
    Word Γ (fun a => (z a).resume (q a) (r a)) := by
  have ha := Solvable.absent (fun a => (z a).groupAct) r hr
  obtain ⟨gens,rep⟩ :=
    Solvable.parts (fun a => (z a).groupAct) r h.basic.parent.degree hr
  have next := update (z := z) h (fun a => Induced.defaultCoset (r a)) gens rep
  exact (Word.iteEq ha (Num.const Γ 1) (Word.const Γ [false,false])
    ((Word.bit Γ true).append next.write)).congr fun a =>
      (z a).resume_eq (q a) (r a)

end Live

end GI.RAM.First.Quartic.Inflation.Affine.Digit

