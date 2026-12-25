module

public import GIMachine.First.Quartic.Radical.Kernel
public import GIMachine.First.Affine.Radical.Result

@[expose] public section

/-!
# One transition of the radical walk

The state type depends on the proof exponent for each input. Only the
three ordered lists are serialized. The test for a strict extension,
the choice of the atom and the test for perfectness are independent
of that exponent.
-/

namespace GI.RAM.First.Quartic.Walk

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.RadicalRun

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ i, ImageTask (d i) 10}
    (r : Rates) (hd : ∀ i, 5 ≤ d i)
    (s : ∀ i, Radical.State (x i) (Fixed.Quartic.exponent (d i)))
    (h : Affine.Data Γ x) (hP : Num Γ (fun i => GI.Quartic.requestScale (d i)))

theorem read (hn : Num Γ (fun i => (x i).b)) (hw : Word Γ (fun i => frame (s i))) :
    Image.Given Γ x (fun i => (s i).current) ∧
    Image.Given Γ x (fun i => (s i).base) ∧ Word Γ (fun i => tail (s i)) := by
  obtain ⟨hc,hp⟩ := Affine.Refine.split_node (U := fun i => (s i).current) hn hw
  exact ⟨hc,Affine.Refine.split_node (U := fun i => (s i).base) hn hp⟩

theorem write {K U : ∀ i, Node (x i)} (hk : Image.Given Γ x K)
    (hu : Image.Given Γ x U) (hb : Image.Given Γ x (fun i => (s i).base))
    (ht : Word Γ (fun i => tail (s i))) :
    Word Γ (fun i => record (s i) (K i) (U i)) := by
  have count : Num Γ (fun i => (Affine.markers (s i)).length) :=
    ht.headField.congr (fun _ => field_zero _ _)
  have rows : Word Γ (fun i =>
      (Affine.markers (s i)).flatMap (Codec.permutation (x i).b).list.put) :=
    (ht.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  exact Word.append hk (Word.append hb
    ((count.add (Num.const _ 1)).put.append (Word.append hu rows)))

include hd h hP

theorem active (ht : ∀ i, (s i).base.group < (s i).current.group)
    (hk : Image.Given Γ x (fun i => (s i).current))
    (hb : Image.Given Γ x (fun i => (s i).base))
    (hm : Word Γ (fun i => tail (s i))) :
    Word Γ (fun i => frame (next (Fixed.Quartic.locator r (d i)) (s i))) := by
  have found := Atom.generalFinder.find x (fun i => (s i).base) (fun i => (s i).current)
    ht h.size hb hk
  have hu : Image.Given Γ x (fun i => growth (s i) (ht i)) :=
    h.toData.grow hb (g := fun i => ((s i).base.findAtom (s i).current (ht i)).elem) found
  let p := fun i => perfect (s i) (ht i)
  have test : Num Γ (fun i => Image.bit (p i)) := perfect_num h.toData hb hu
  refine Image.cases_word test ?_ ?_
  · let e := @Subtype.val α p
    let z := fun j => Affine.Chart.Job.mk _ (hd (e j)) (x (e j)) (s (e j)).base
      (growth (s (e j)) (ht (e j))) (Affine.RadicalRun.step (s (e j)) (ht (e j)) j.property)
    have hc := centralizer r z (fun j => (s (e j)).current)
      ⟨reindex h e,hb.reindex e,hu.reindex e⟩ (hk.reindex e) (hP.reindex e)
    apply (write (fun j => s (e j)) hc (hu.reindex e) (hb.reindex e) (hm.reindex e)).congr
    intro j
    exact (next_record _ (s (e j)) (ht (e j)) j.property).symm
  · let e := @Subtype.val α (fun i => ¬p i)
    apply (restart_word (h.toData.reindex e) (hu.reindex e)).congr
    intro j
    exact (next_restart _ (s (e j)) (ht (e j)) j.property).symm

theorem transition (hw : Word Γ (fun i => frame (s i))) :
    Word Γ (fun i => frame (next (Fixed.Quartic.locator r (d i)) (s i))) := by
  obtain ⟨hk,hb,hm⟩ := read s h.size hw
  let p := fun i => (s i).current.group ≤ (s i).base.group
  have test : Num Γ (fun i => Image.bit (p i)) := h.toData.included hk hb
  refine Image.cases_word test ?_ ?_
  · let e := @Subtype.val α p
    apply (hw.reindex e).congr
    intro j
    exact congrArg frame (stopped _ (s (e j)) j.property).symm
  · let e := @Subtype.val α (fun i => ¬p i)
    exact active r (fun j => hd (e j)) (fun j => s (e j))
      (reindex h e) (hP.reindex e) (fun j => lt_of_le_not_ge (s (e j)).above j.property)
      (hk.reindex e) (hb.reindex e) (hm.reindex e)

end GI.RAM.First.Quartic.Walk
