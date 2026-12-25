module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Access
public import GIMachine.Quartic.Elimination.Result

@[expose] public section

/-!
# Access to the finite data of an affine problem

The formulas use the public degree and the supplied ordering on the
permutation representation. The two coordinate counts are independent.
A single matrix can be extracted from the packed action tensor.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic GI.RAM.Quartic.Aligned.Common

variable {α : Type} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}

structure Data (Γ : Context α) (u : ∀ a, (M a).G →* Perm (m a)) (x : ∀ a, Job (M a)) : Prop where
  prime : Num Γ p
  degree : Num Γ m
  width : Num Γ (fun a => (M a).coords.tests.length)
  perms : PermList Γ (fun a => (M a).gens.map (u a))
  basis : Word Γ (fun a => Elimination.rows (M a).coords.tests (M a).coords.gens)
  offsets : Word Γ (fun a => Elimination.rows (M a).coords.tests ((M a).gens.map (x a).f))
  actions : Word Γ (fun a => matrices (M a))
  target : Word Γ (fun a => Elimination.row (M a).coords.tests (x a).target)

namespace Data

variable {Γ : Context α} {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

private theorem split {n : α → ℕ} {w : α → Bits}
    (h : Word Γ (fun a => Codec.nat.put (n a) ++ w a)) : Num Γ n ∧ Word Γ w :=
  ⟨h.headField.congr (fun _ => field_zero _ _),
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)⟩

theorem read (h : Word Γ (fun a => packet (u a) (x a))) : Data Γ u x := by
  unfold packet at h
  obtain ⟨hp,r⟩ := split h
  obtain ⟨hm,r⟩ := split r
  obtain ⟨hw,r⟩ := split r
  obtain ⟨hg,r⟩ := Fields.split r
  obtain ⟨hb,r⟩ := Fields.split r
  obtain ⟨hf,r⟩ := Fields.split r
  obtain ⟨ha,ht⟩ := Fields.split r
  exact ⟨hp,hm,hw,hg,hb,hf,ha,ht⟩

variable (h : Data Γ u x)
include h

theorem write : Word Γ (fun a => packet (u a) (x a)) :=
  h.prime.put.append (h.degree.put.append (h.width.put.append
    ((Fields.frame_word h.perms).append ((Fields.frame_word h.basis).append
      ((Fields.frame_word h.offsets).append ((Fields.frame_word h.actions).append h.target))))))

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Data Δ (M := fun z => M (e z)) (fun z => u (e z)) (fun z => x (e z)) :=
  ⟨h.prime.pull e r he,h.degree.pull e r he,h.width.pull e r he,Word.pull h.perms e r he,
    h.basis.pull e r he,h.offsets.pull e r he,h.actions.pull e r he,h.target.pull e r he⟩

theorem reindex {β : Type} (e : β → α) :
    Data (Γ.reindex e) (M := fun z => M (e z)) (fun z => u (e z)) (fun z => x (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (k : α → ℕ) :
    Data (Γ.bindFin k) (M := fun z => M z.1) (fun z => u z.1) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun a => (M a).gens.length) :=
  h.perms.count.congr (fun _ => List.length_map _)

theorem height : Num Γ (fun a => (M a).coords.gens.length) :=
  Elimination.count h.basis

theorem dimension : Num Γ (fun a => (M a).dimension) :=
  Elimination.rank (fun a => (M a).coords.tests) (fun a => (M a).coords.gens)
    h.prime h.width h.basis

theorem image (i : ∀ a, Fin (M a).gens.length) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests
      (images (M a) ((M a).gens.get (i a)))) :=
  image_word (M := M) h.width h.height h.actions i hi

theorem offset (i : ∀ a, Fin (M a).gens.length) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => Elimination.row (M a).coords.tests
      ((x a).f ((M a).gens.get (i a)))) := by
  let j := fun a => (i a).cast (List.length_map (f := (x a).f)).symm
  apply (Elimination.row_at h.width h.offsets (i := j) hi).congr
  intro a
  simp only [j,List.get_eq_getElem,Fin.val_cast,List.getElem_map]

theorem generator (i : ∀ a, Fin (M a).gens.length) (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => u a ((M a).gens.get (i a))) :=
  Atom.Probe.get (l := fun a => (M a).gens) (f := fun a => u a)
    h.perms h.degree (i := i) hi

end Data
end GI.RAM.First.Quartic.Inflation.Affine
