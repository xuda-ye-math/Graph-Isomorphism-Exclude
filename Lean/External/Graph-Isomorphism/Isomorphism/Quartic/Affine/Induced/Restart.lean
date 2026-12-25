module

public import Isomorphism.Quartic.Affine.Induced.Read
public import Isomorphism.Quartic.Affine.Induced.Success
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Writing the scalar restart and restoring the projective witness

All changes are on the original permutation cover. In particular,
compressing the stabilizer after mapping it into permutations
selects exactly the ordered list used by the residual problem.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced.Success

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {A : Frame.Images} {E : Short.Engine}
    {a i : ℕ} (s : α → Success A E a i)

theorem target (h : FinalData Γ (fun t => (s t).z))
    (hr : Scan.Table Γ (fun t => (s t).z.u (s t).b.rep)) :
    Word Γ (fun t => Elimination.row (s t).z.M.coords.tests (s t).digit.T.target) := by
  let g := fun t => (s t).b.rep⁻¹
  have hg : Scan.Table Γ (fun t => (s t).z.u (g t)) :=
    (hr.inv h.parent.degree).congr fun t => congrArg (Codec.permutation _).put
      (map_inv (s t).z.u (s t).b.rep).symm
  exact Change.on_vector h.parent g (fun t => (s t).z.w)
    (h.parent.evaluate (fun t => (s t).z.view.faithful) g hg).1 h.target

theorem generators (h : FinalData Γ (fun t => (s t).z))
    (hg : PermList Γ (fun t => (s t).b.generators.map (s t).z.u)) :
    PermList Γ (fun t => (s t).digit.T.gens.map (s t).z.u) := by
  apply Word.congr (hg.compressed h.parent.degree)
  intro t
  exact congrArg (Codec.permutation _).list.put (Atom.Grow.reduce_map (s t).z.M.domain
    (s t).z.u (s t).z.view.faithful (s t).b.generators).symm

theorem restart (hw : Word Γ (fun t => pending A E (s t).z)) :
    Word Γ (fun t => Driver.frame (s t).keep ++ (s t).digit.argument) := by
  unfold pending at hw
  obtain ⟨hx,hy⟩ := Fields.split hw
  have h := FinalData.read (z := fun t => (s t).z) hx
  have hb : Word Γ (fun t => Solvable.reply (s t).z.u (some (s t).b)) :=
    hy.congr (fun t => congrArg (Solvable.reply _) (s t).hb)
  obtain ⟨hg,hr⟩ := Solvable.parts (fun t => (s t).z.u) (fun t => some (s t).b)
    h.parent.degree hb
  have hkeep : Word Γ (fun t => (s t).keep) := h.parent.degree.put.append hr
  exact (Fields.frame_word hkeep).append ((Fields.frame_word h.chain.recorded.write).append
    ((Fields.frame_word h.source).append ((Fields.frame_word (target s h hr)).append
      ((Fields.frame_word (generators s h hg)).append (h.scale.put.append h.parent.write)))))

theorem restore (hw : Word Γ (fun t => Driver.frame (s t).keep ++ (s t).digit.output E)) :
    Word Γ (fun t => (ending A E a i).output (s t).z) := by
  obtain ⟨hk,hq⟩ := Fields.split hw
  unfold keep at hk
  obtain ⟨hm,hr⟩ := Labels.readNat hk
  exact (Solvable.shift (fun t => (s t).z.u) (fun _ => MonoidHom.id _)
    (fun t => (s t).b.rep) (fun t => ((s t).digit.T.run E (s t).z.hs).answer)
    hm hr hq).congr fun t => (s t).answer.symm

end GI.RAM.First.Quartic.Inflation.Affine.Induced.Success
