module

public import GIMachine.First.Atom.Number

@[expose] public section

/-!
# A faithful view on the disjoint union of a domain and a second action

The second action may have a kernel. The original domain still separates
group elements. Only the numbering uses the original points first.
The base for sifting can list the second action first.
-/

noncomputable section

namespace GI.RAM.First.Atom.Pointwise

open GI.Service
open GI.Faithful (Perm)

variable (v : View) {Y : Type} [Fintype Y] [DecidableEq Y]
    (σ : RightAction v.G Y) {m : ℕ} (e : Y ≃ Fin m)

abbrev joined : View :=
  let t := (v.e.sumCongr e).trans finSumFinEquiv
  { G := v.G
    X := v.X ⊕ Y
    D :=
      { ρ := v.D.ρ.sum σ
        faithful := by
          intro g h he
          apply v.D.ρ.eq_of_act_eq v.D.faithful
          intro x
          have hi := congrArg (fun p : Equiv.Perm (v.X ⊕ Y) => p⁻¹ (.inl x)) he
          rw [RightAction.inv_toPerm_apply, RightAction.inv_toPerm_apply,
            RightAction.sum_inl, RightAction.sum_inl] at hi
          exact Sum.inl.inj hi
        points := (List.finRange (v.n + m)).map t.symm
        covers := fun x => List.mem_map.mpr ⟨t x, List.mem_finRange _, t.symm_apply_apply _⟩
        nodup := (List.nodup_finRange _).map t.symm.injective }
    n := v.n + m
    e := t
    order := by simp [List.map_map, Function.comp_def] }

theorem number_left (x : v.X) :
    (joined v σ e).e (.inl x) = Fin.castAdd m (v.e x) := by
  exact finSumFinEquiv_apply_left (v.e x)

theorem number_right (y : Y) :
    (joined v σ e).e (.inr y) = Fin.natAdd v.n (e y) := by
  exact finSumFinEquiv_apply_right (e y)

theorem left_action (g : v.G) (i : Fin v.n) :
    (joined v σ e).act g (Fin.castAdd m i) = Fin.castAdd m (v.act g i) := by
  obtain ⟨x,rfl⟩ := v.e.surjective i
  rw [← number_left v σ e, (joined v σ e).agrees, v.agrees, RightAction.toPerm_apply,
    RightAction.toPerm_apply]
  exact number_left v σ e (v.D.ρ.act x g⁻¹)

theorem right_action (g : v.G) (i : Fin m) :
    (joined v σ e).act g (Fin.natAdd v.n i) =
      Fin.natAdd v.n (e.permCongrHom (σ.toPerm g) i) := by
  obtain ⟨y,rfl⟩ := e.surjective i
  rw [← number_right v σ e, (joined v σ e).agrees, RightAction.toPerm_apply]
  change _ = Fin.natAdd v.n (e (σ.toPerm g (e.symm (e y))))
  rw [e.symm_apply_apply, RightAction.toPerm_apply]
  exact number_right v σ e (σ.act y g⁻¹)

end GI.RAM.First.Atom.Pointwise
