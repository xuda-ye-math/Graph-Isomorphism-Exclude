module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Evaluating a quotient from aligned lifts

Lifts of a generating list together with the kernel generators generate
the source. Their images are respectively the original generators and
identities. Paired lifting then evaluates the map on the prescribed
ordered source generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

section Algebra

variable {G H : Type} [Group G] [Group H] (f : G →* H) (e : H → G)
    (he : ∀ x, f (e x) = x) (r : List H) (t : List G)

include he in
theorem generates (hr : listGroup r = ⊤) (ht : listGroup t = f.ker) :
    listGroup (r.map e ++ t) = ⊤ := by
  have hk : f.ker ≤ listGroup (r.map e ++ t) := by
    rw [← ht,listGroup_append]
    exact le_sup_right
  have hall : (listGroup (r.map e ++ t)).map f = ⊤ := by
    apply top_unique
    rw [← hr,listGroup,Subgroup.closure_le]
    intro x hx
    exact ⟨e x,Subgroup.subset_closure (List.mem_append_left _ (List.mem_map_of_mem hx)),he x⟩
  rw [← Subgroup.comap_map_eq_self hk,hall,Subgroup.comap_top]

include he in
theorem images {A : Type} [Group A] (u : H →* A) (ht : listGroup t = f.ker) :
    (r.map e ++ t).map (u.comp f) = r.map u ++ t.map (fun _ => 1) := by
  rw [List.map_append,List.map_map]
  congr 1
  · simp only [Function.comp_def,MonoidHom.comp_apply,he]
  apply List.map_congr_left
  intro x hx
  have h : x ∈ f.ker := ht ▸ (show x ∈ listGroup t from Subgroup.subset_closure hx)
  rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp h,map_one]

end Algebra

theorem recover {α : Type} {Γ : Context α} (v w : α → Atom.View)
    (s : ∀ a, List (v a).G) (r : ∀ a, List (w a).G) (hr : ∀ a, listGroup (r a) = ⊤)
    (f : ∀ a, (v a).G →* (w a).G) (e : ∀ a, (w a).G → (v a).G)
    (he : ∀ a x, f a (e a x) = x) (t : ∀ a, List (v a).G)
    (ht : ∀ a, listGroup (t a) = (f a).ker)
    (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ (fun a => (w a).n))
    (hg : Shown Γ v s) (hu : Shown Γ v t) (hw : Shown Γ w r)
    (hl : Shown Γ v (fun a => (r a).map (e a))) :
    PermList Γ (fun a => (s a).map ((w a).act.comp (f a))) := by
  let b := fun a => (r a).map (e a) ++ t a
  have hb : Shown Γ v b := by
    apply Word.congr (hl.append hu)
    intro a
    simp only [b,List.map_append]
  have hlen := Atom.Probe.count (l := t) (f := fun a => (v a).act) hu
  have hi := Atom.Probe.mapTables (l := t) (n := fun a => (w a).n) (fun _ _ => 1)
    hlen (Scan.Table.identity (hm.liftFin _))
  have hh : PermList Γ (fun a => (b a).map ((w a).act.comp (f a))) := by
    apply Word.congr (hw.append hi)
    intro a
    exact congrArg (Codec.permutation (w a).n).list.put
      (images (f a) (e a) (he a) (r a) (t a) (w a).act (ht a)).symm
  exact Atom.Lift.transfer (fun a => (v a).act) (fun a => (w a).act.comp (f a))
    (fun a => (v a).faithful) b s
    (fun a => generates _ _ (he a) _ _ (hr a) (ht a)) hn hm hb hh hg

end GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate
