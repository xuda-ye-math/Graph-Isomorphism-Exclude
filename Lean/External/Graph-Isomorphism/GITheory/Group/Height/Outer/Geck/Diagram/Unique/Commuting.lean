module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Ordered products of commuting subgroups

For a finite family with commuting distinct factors, one copy of each
subgroup suffices to write every element of the join. The factors can
be taken in any prescribed order.
-/

namespace GI.Geck.Bruhat

variable {I G : Type*} [Group G]

private theorem multiply_products {T : Finset I} {S : I → Subgroup G}
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, Commute x y)
    {f g : I → G} (hf : ∀ i, f i ∈ S i) (hg : ∀ i, g i ∈ S i)
    (L : List I) (hn : L.Nodup) (hm : ∀ i ∈ L, i ∈ T) :
    (L.map (fun i => f i * g i)).prod = (L.map f).prod * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    have hm' : ∀ j ∈ L, j ∈ T := fun j hj => hm j (List.mem_cons_of_mem _ hj)
    have ht : Commute (g i) (L.map f).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact hc i (hm i List.mem_cons_self) j (hm' j hj)
        (fun e => hi (e.symm ▸ hj)) _ (hg i) _ (hf j)
    simp only [List.map_cons, List.prod_cons, ih hL hm', mul_assoc]
    rw [ht.left_comm]

theorem commuting_subgroups_product (T : Finset I) (S : I → Subgroup G)
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, Commute x y)
    (L : List I) (hn : L.Nodup) (hm : ∀ i, i ∈ L ↔ i ∈ T)
    (g : G) (hg : g ∈ ⨆ i, ⨆ _ : i ∈ T, S i) :
    ∃ f : I → G, (∀ i, f i ∈ S i) ∧ g = (L.map f).prod := by
  classical
  let Q : G → Prop := fun z => ∃ f : I → G, (∀ i, f i ∈ S i) ∧ z = (L.map f).prod
  have h1 : Q 1 := ⟨fun _ => 1, fun i => (S i).one_mem, by simp⟩
  have hmul : ∀ x y, Q x → Q y → Q (x * y) := by
    rintro x y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨fun i => u i * v i, fun i => (S i).mul_mem (hu i) (hv i),
      (multiply_products hc hu hv L hn (fun i => (hm i).mp)).symm⟩
  refine Subgroup.iSup_induction _ (C := Q) hg ?_ h1 hmul
  intro i x hx
  refine Subgroup.iSup_induction _ (C := Q) hx ?_ h1 hmul
  intro hi y hy
  refine ⟨fun j => if j = i then y else 1, ?_, ?_⟩
  · intro j
    dsimp only
    split
    · next he => subst j; exact hy
    · exact (S j).one_mem
  rw [List.prod_map_eq_pow_single i _ (fun j hj _ => ite_eq_right hj),
    List.count_eq_one_of_mem hn ((hm i).mpr hi), pow_one, ite_eq_left rfl]

end GI.Geck.Bruhat
