module

public import GIMachine.First.Atom.Pointwise.Columns
public import GIMachine.First.Atom.Pointwise.Roster
public import GITheory.Group.Services.Search.Lifts

@[expose] public section

/-!
# Simultaneous numbering of two faithful actions

The domain used for lifting is the full product group on the disjoint
union of the two point domains. The first block records the source
action and the second block records the target action. The sifting
base will visit the target block first.
-/

noncomputable section

namespace GI.RAM.First.Atom.General.Paired

open Formula GI.Service

variable (v w : View)

abbrev view : View :=
  let e := (v.e.sumCongr w.e).trans finSumFinEquiv
  { G := v.G × w.G
    X := v.X ⊕ w.X
    D :=
      { ρ := GI.Paired.action v.D.ρ w.D.ρ
        faithful := by
          intro g h he
          refine Prod.ext (v.D.ρ.eq_of_act_eq v.D.faithful ?_)
            (w.D.ρ.eq_of_act_eq w.D.faithful ?_)
          · intro x
            have hi := congrArg (fun p : Equiv.Perm (v.X ⊕ w.X) => p⁻¹ (.inl x)) he
            rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply] at hi
            exact Sum.inl.inj hi
          · intro y
            have hi := congrArg (fun p : Equiv.Perm (v.X ⊕ w.X) => p⁻¹ (.inr y)) he
            rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply] at hi
            exact Sum.inr.inj hi
        points := (List.finRange (v.n+w.n)).map e.symm
        covers := fun x => List.mem_map.mpr ⟨e x,List.mem_finRange _,e.symm_apply_apply _⟩
        nodup := (List.nodup_finRange _).map e.symm.injective }
    n := v.n+w.n
    e := e
    order := by simp [List.map_map,Function.comp_def] }

theorem number_left (x : v.X) :
    (view v w).e (.inl x) = Fin.castAdd w.n (v.e x) :=
  finSumFinEquiv_apply_left _

theorem number_right (y : w.X) :
    (view v w).e (.inr y) = Fin.natAdd v.n (w.e y) :=
  finSumFinEquiv_apply_right _

theorem left (g : v.G × w.G) (i : Fin v.n) :
    (view v w).act g (Fin.castAdd w.n i) = Fin.castAdd w.n (v.act g.1 i) := by
  obtain ⟨x,rfl⟩ := v.e.surjective i
  rw [← number_left v w,(view v w).agrees,v.agrees,RightAction.toPerm_apply,
    RightAction.toPerm_apply]
  exact number_left v w (v.D.ρ.act x g.1⁻¹)

theorem right (g : v.G × w.G) (i : Fin w.n) :
    (view v w).act g (Fin.natAdd v.n i) = Fin.natAdd v.n (w.act g.2 i) := by
  obtain ⟨y,rfl⟩ := w.e.surjective i
  rw [← number_right v w,(view v w).agrees,w.agrees,RightAction.toPerm_apply,
    RightAction.toPerm_apply]
  exact number_right v w (w.D.ρ.act y g.2⁻¹)

variable {α : Type} {Γ : Context α} (v w : α → View)

theorem source_points (hn : Num Γ (fun a => (v a).n)) :
    Word Γ (fun a => Codec.nat.list.put (((v a).D.points.map Sum.inl).map fun x =>
      ((view (v a) (w a)).e x).val)) := by
  apply (Pointwise.all_points v hn).congr
  intro a
  rw [List.map_map]
  apply congrArg Codec.nat.list.put
  exact List.map_congr_left fun x _ => (congrArg Fin.val (number_left (v a) (w a) x)).symm

theorem target_points (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ (fun a => (w a).n)) :
    Word Γ (fun a => Codec.nat.list.put (((w a).D.points.map Sum.inr).map fun y =>
      ((view (v a) (w a)).e y).val)) := by
  apply (Pointwise.ordered (fun a => (w a).D.points) (fun a => (w a).e)
    (fun a => (w a).order) hm hn).congr
  intro a
  rw [List.map_map]
  apply congrArg Codec.nat.list.put
  exact List.map_congr_left fun y _ => (congrArg Fin.val (number_right (v a) (w a) y)).symm

end GI.RAM.First.Atom.General.Paired
