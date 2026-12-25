module

public import GITheory.Auxiliary.SingleExponential.Forest.Detection

@[expose] public section

/-!
# Full top action after fixing the complement

Inspect the largest class whose independence has not been established.
An alleged dependence on its complement would give a simple quotient
there. Previously independent domains can be excluded by restriction,
so the degree and kernel tests rule out that quotient.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree.Crown

open Equiv
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u : T.tops H)

def Largest : Prop :=
  ∀ v : T.tops H, ¬Independent H (R.area v) →
    (T.children v.val).card ≤ (T.children u.val).card

theorem outside_top (ht : ∀ v, R.Thin v) (hm : R.Largest u) :
    (R.fibers u (ht u)).outside.ker.map (R.project u) = ⊤ := by
  let B := R.fibers u (ht u)
  have h := R.many u
  have := alternatingGroup.isSimpleGroup (by omega : 5 ≤ Nat.card (T.children u.val))
  have := Alternating.perfect (by omega : 5 ≤ Nat.card (T.children u.val))
  have hk := ((B.outside.normal_ker).map _ (R.project_onto u)).eq_bot_or_eq_top
  refine hk.resolve_left ?_
  intro he
  have hx : ∀ g : H, (∀ x ∈ (R.area u)ᶜ, g.val x = x) → R.project u g = 1 := by
    intro g hg
    have ho : g ∈ B.outside.ker := by
      rw [B.outside_ker,show B.domain = R.area u from R.fibers_domain u _]
      exact fun x hn => hg x (Finset.mem_compl.mpr hn)
    exact (Subgroup.map_eq_bot_iff _).mp he ho
  obtain ⟨w,hw,hwo,hl,e,he⟩ := (R.outside_reduced u).locate R.valid _
    (R.project_onto u) hx
  obtain ⟨v,hv,hle⟩ := T.top_of_active hw
  obtain ⟨x,hx⟩ := T.inhabited _ (T.active_node hw)
  let j : T.tops H := ⟨v,hv⟩
  have hne := R.top_outside u (v := j) (hle hx) (Finset.mem_compl.mp (hwo hx))
  have hsize := hm j (R.not_independent u j hle hne e he)
  have hwv : w = v := R.top_of_size j (ht j) hw hle
    (hsize.trans (R.same_arity u hl e).ge)
  subst w
  exact hne (R.same_kernel u j e he)

theorem independent (ht : ∀ v, R.Thin v)
    (hf : ∀ v, (R.fibers v (ht v)).next = ⊤) : ∀ v, Independent H (R.area v) := by
  by_contra! hi
  obtain ⟨v,hv⟩ := hi
  let d := Finset.univ.filter fun i : T.tops H => ¬Independent H (R.area i)
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image d (fun i => (T.children i.val).card)
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  have hx : R.Largest w := fun j hj => hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  apply (Finset.mem_filter.mp hw).2
  rw [← R.fibers_domain w (ht w)]
  exact (R.fiber_reduced w _).independent R.valid (hf w) (R.outside_top w ht hx)

theorem narrow_step (ht : R.Thin u) (hn : (R.fibers u ht).next ≠ ⊤) :
    T.Step H T ((R.fibers u ht).next.map H.subtype) ∧
      T.bank ((R.fibers u ht).next.map H.subtype) < T.bank H := by
  apply (R.fiber_reduced u ht).step R.valid hn
  intro i
  change (R.tile u i).card ^ 2 < Fintype.card (T.children u.val)
  rw [R.size_tile,Fintype.card_coe]
  exact ht

end GI.Auxiliary.SingleExponential.Forest.Tree.Crown
