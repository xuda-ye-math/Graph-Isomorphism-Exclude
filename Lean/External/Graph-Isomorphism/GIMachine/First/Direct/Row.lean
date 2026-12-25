module

public import GIMachine.First.Direct.Access
public import GIMachine.First.Factor.Lift

@[expose] public section

/-!
# Recovering the action on rows from a faithful element

Sift through the first domain of the supplied paired generators.
Every matching lift acts identically on the second domain, since
the first action is faithful on the entire ambient group.
-/

namespace GI.RAM.First.Direct

open Formula GI.Tables GI.Tables.Fixed.Joint Factor

section Recover

variable {H : Type} [Group H] {d s b : ℕ} (R : Faithful.Numbered d s H)
    (σ : H →* Faithful.Perm b) (g : H)

theorem recoverPair :
    Sift.recover (action s b) (rest s b) (initial s b)
      (R.gens.map (R.action.prod σ)) (R.action g,1) = (R.action g,σ g) := by
  let l := R.gens.map (R.action.prod σ)
  have base : Sift.IsBase (action s b) (rest s b ++ initial s b) (listGroup l) := by
    apply Sift.isBase_of_faithful _ (faithful s b)
    rintro (i | i)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have exactList : listGroup l = (R.action.prod σ).range := by
    rw [show l = _ from rfl,listGroup_map,R.generated,Subgroup.map_top]
  have hit : (R.action.prod σ) g ∈ listGroup l := exactList.symm ▸ ⟨g,rfl⟩
  have agree := Sift.recover_agrees _ _ _ base hit (g := (R.action g,1)) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rfl)
  have member := Sift.recover_mem _ _ _ base (R.action g,1)
  rw [exactList] at member
  obtain ⟨y,hy⟩ := member
  have same : (R.action y)⁻¹ = (R.action g)⁻¹ := by
    apply Equiv.ext
    intro i
    have h := agree (.inl i) (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    rw [← hy] at h
    exact Sum.inl.inj h
  have h := R.injective (inv_injective same)
  exact hy.symm.trans (congrArg (R.action.prod σ) h)

end Recover

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    (u : ∀ i, Section (d i) (s i) (H i)) (h : Given Γ u)

include h in
theorem rowAction (g : ∀ i, H i) (hg : Scan.Table Γ (fun i => (u i).base.action (g i))) :
    Scan.Table Γ (fun i => (u i).source.toPerm (g i)) := by
  let b := fun i => (u i).n
  let l := fun i => (u i).base.gens.map ((u i).base.action.prod (u i).source.toPerm)
  let p := fun i => ((u i).base.action (g i),(1 : Faithful.Perm (b i)))
  have seed : Scan.Record Γ p := ⟨hg,Scan.Table.identity h.rows⟩
  have z := Atom.Recover.recover (fun i => view (s i) (b i)) l
    (fun i => rest (s i) (b i)) (fun i => initial (s i) (b i)) p (h.size.add h.rows)
    (pack_list h.size h.rows h.ambient) (rest_word b h.size)
    (initial_word h.size h.rows) (pack h.size h.rows seed)
  have q := unpack (p := fun i => Sift.recover (action (s i) (b i)) (rest (s i) (b i))
    (initial (s i) (b i)) (l i) (p i)) h.size h.rows z
  apply Word.congr q.right
  intro i
  simp only [l,p,b,recoverPair]

end GI.RAM.First.Direct
