module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Images
public import GITheory.Group.Height.Outer.Orthogonal.Sylow.Index

@[expose] public section

/-!
# At most three classes of orthogonal translation groups

After fixing a projected Sylow subgroup, there is one ordinary
possibility and at most two from maximal split subspaces. This
counts the possible extra images without assuming a classification
of diagram automorphisms.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] {R : QuadraticForm F Z}

variable [Finite F] [Finite Z] (hr : Regular R) {T : Type*} [Group T]
    (q : Omega R →* T)

include hr in
theorem extra_collision (S : Subgroup (Omega R)) (f : Fin 3 → Subgroup T)
    (h : ∀ i, Extra q S (f i)) : ¬ Function.Injective f := by
  intro hi
  choose D hd hs hm he using h
  have hl (i j : Fin 3) : Linked (modelQ R) (D i) (D j) :=
    linked_of_stable hr (hd i).singular (fun g hg => hs j g (hm i hg))
  have hn : Function.Injective D := by
    intro i j hij
    apply hi
    rw [he i,he j,hij]
  have hh := full_unique (hd 0) (hd 1) (hd 2) (hl 0 1) (hl 0 2) (hl 1 2) (hl 2 1)
    (hn.ne (by decide)) (hn.ne (by decide))
  exact (by decide : (1 : Fin 3) ≠ 2) (hn hh)

private theorem four {X : Type*} (c : X) (p : X → Prop)
    (h : ∀ f : Fin 3 → X, (∀ i, p (f i)) → ¬ Function.Injective f)
    (f : Fin 4 → X) (hf : ∀ i, f i = c ∨ p (f i)) : ¬ Function.Injective f := by
  intro hi
  by_cases he : ∃ i, f i = c
  · obtain ⟨i,hei⟩ := he
    apply h (f ∘ i.succAbove) _ (hi.comp (Fin.succAbove_right_injective (p := i)))
    exact fun j => (hf _).resolve_left fun hj => Fin.succAbove_ne i j (hi (hj.trans hei.symm))
  exact h (f ∘ Fin.castSucc) (fun j => (hf _).resolve_left fun hj => he ⟨_,hj⟩)
    (hi.comp (Fin.castSucc_injective _))

theorem at_most_three (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R)) (S : Sylow (ringChar F) (Omega R))
    (hh : H hr ≤ S.toSubgroup) (f : Fin 4 → MulAut T)
    (hf : ∀ i, (S.toSubgroup.map q).map (f i).toMonoidHom = S.toSubgroup.map q) :
    ¬ Function.Injective (fun i => ((H hr).map q).map (f i).toMonoidHom) :=
  four _ (Extra q S.toSubgroup) (extra_collision hr q S.toSubgroup) _
    (fun i => alternatives hr q hq hk S hh (f i) (hf i))

end GI.Height.OuterBudget.Quad.Recognize

namespace GI.Height.OuterBudget.Quad

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}

theorem recognize (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R)) :
    ∃ U : Subgroup (MulAut T), U.index ≤ 3 ∧
      ∀ a ∈ U, ∃ t : T, (translations hr q).map a.toMonoidHom =
        (translations hr q).map (MulAut.conj t).toMonoidHom := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : Finite (Omega R) := Finite.of_injective (fun g : Omega R => g.val.toFun)
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  have hp : IsPGroup (ringChar F) (H hr) := by
    rw [← Recognize.line_flag hr]
    exact Recognize.flag_pgroup
  obtain ⟨S,hh⟩ := hp.exists_le_sylow
  rw [← map_H hr q]
  exact Sylows.index_three_map q hq S _ (Recognize.at_most_three hr q hq hk S hh)

end GI.Height.OuterBudget.Quad
