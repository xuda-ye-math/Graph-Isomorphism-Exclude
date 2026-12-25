module

public import GITheory.Table.Fixed.OrbitLayer

@[expose] public section

/-!
# Binary matching modulo a normal subgroup

Counts of marked points in each orbit give a necessary test for every
pair of binary strings. If one string is constant on each orbit then
the test is sufficient. The second string need not be tested for
constancy in advance.
-/

namespace GI.Faithful.Rows

open GI.Tables.Fixed

variable {G : Type} [Group G] {n : ℕ} {ρ : RightAction G (Fin n)}
    {N : Subgroup G} (p : OrbitLayer ρ N) (a b : Fin n → Bool)

def fiber (i : Fin p.count) := Finset.univ.filter fun x => p.layer.parent x = i

theorem mem_fiber (x : Fin n) (i : Fin p.count) :
    x ∈ fiber p i ↔ p.layer.parent x = i := by
  simp [fiber]

def marks (i : Fin p.count) := (fiber p i).filter fun x => a x = true

def histogram (i : Fin p.count) := (marks p a i).card

theorem mem_marks (x : Fin n) (i : Fin p.count) :
    x ∈ marks p a i ↔ p.layer.parent x = i ∧ a x = true := by
  rw [marks,Finset.mem_filter,mem_fiber]

theorem counts_move (g : G) (i : Fin p.count) :
    histogram p (fun x => b (ρ.act x g)) i = histogram p b (p.action.act i g) := by
  apply Finset.card_bij' (fun x _ => ρ.act x g) (fun x _ => ρ.act x g⁻¹)
  · intro x hx
    obtain ⟨hp,hb⟩ := (mem_marks _ _ _ _).mp hx
    exact (mem_marks _ _ _ _).mpr ⟨by rw [p.layer.respects,hp],hb⟩
  · intro x hx
    obtain ⟨hp,hb⟩ := (mem_marks _ _ _ _).mp hx
    exact (mem_marks _ _ _ _).mpr
      ⟨by rw [p.layer.respects,hp,p.action.act_inv],by rw [ρ.inv_act]; exact hb⟩
  · exact fun x _ => ρ.act_inv _ _
  exact fun x _ => ρ.inv_act _ _

theorem count_test (g : G) (h : ∀ x, a x = b (ρ.act x g)) :
    ∀ i, histogram p a i = histogram p b (p.action.act i g) := by
  rw [show a = fun x => b (ρ.act x g) from funext h]
  exact counts_move p b g

theorem uniform (h : N ≤ ρ.colorStabilizer a) {x y : Fin n}
    (he : p.layer.parent x = p.layer.parent y) : a x = a y := by
  obtain ⟨g,hg,rfl⟩ := (p.same _ _).mp he
  exact (ρ.mem_colorStabilizer a _).mp (h hg) _

theorem same_counts (h : N ≤ ρ.colorStabilizer a)
    (he : ∀ i, histogram p a i = histogram p b i) : a = b := by
  funext x
  let i := p.layer.parent x
  have hx : x ∈ fiber p i := (mem_fiber _ _ _).mpr rfl
  have hm := he i
  cases ha : a x with
  | false =>
    have hz : marks p a i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hp,ht⟩ := (mem_marks _ _ _ _).mp hy
      exact Bool.false_ne_true (ha.symm.trans ((uniform p a h hp.symm).trans ht))
    have hb : marks p b i = ∅ := Finset.card_eq_zero.mp (hm.symm.trans
      (by rw [histogram,hz,Finset.card_empty]))
    cases hx' : b x with
    | false => rfl
    | true => exact False.elim (Finset.notMem_empty _ (hb ▸ (mem_marks _ _ _ _).mpr ⟨rfl,hx'⟩))
  | true =>
    have hl : histogram p a i = (fiber p i).card := by
      apply Finset.card_filter_eq_iff.mpr
      intro y hy
      exact (uniform p a h ((mem_fiber _ _ _).mp hy)).trans ha
    exact (Finset.card_filter_eq_iff.mp (hm.symm.trans hl) x hx).symm

theorem count_iff (h : N ≤ ρ.colorStabilizer a) (g : G) :
    (∀ x, a x = b (ρ.act x g)) ↔
    ∀ i, histogram p a i = histogram p b (p.action.act i g) := by
  refine ⟨count_test p a b g,fun he => ?_⟩
  exact congrFun (same_counts p a (fun x => b (ρ.act x g)) h
    fun i => (he i).trans (counts_move p b g i).symm)

end GI.Faithful.Rows
