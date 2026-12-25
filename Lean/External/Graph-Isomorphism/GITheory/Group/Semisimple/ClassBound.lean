module

public import GITheory.Group.Semisimple.Adjoin

@[expose] public section

/-!
# A bound on automorphisms from one class and one subgroup

Record arbitrary images of the subgroup generators and one class
representative. After this the extra list has at most the number of
choices paid for by the index growth.
-/

namespace GI.Simple

variable {T H : Type*} [Group T] [Group H] [Finite T]
variable {f : H →* T} {t : T} {k b a d : ℕ}

/-- The two lists have different costs. Entries in the second list
all lie in the conjugacy class of `t`. -/
theorem aut_mixed (r s : List T) (h : listGroup (r ++ s) = ⊤)
    (hs : ∀ x ∈ s, x ∈ conjugatesOf t) :
    Nat.card (MulAut T) ≤ Nat.card T * Nat.card T ^ r.length *
      (conjugatesOf t).ncard ^ s.length := by
  let rep : T → MulAut T := Function.invFun (fun e : MulAut T => e t)
  have hr (e : MulAut T) : rep (e t) t = e t :=
    Function.invFun_eq (f := fun e : MulAut T => e t) ⟨e,rfl⟩
  let normalized (e : MulAut T) := e.trans (rep (e t)).symm
  have hn (e : MulAut T) : normalized e t = t :=
    (rep (e t)).symm_apply_eq.mpr (hr e).symm
  let next (e : MulAut T) (i : Fin s.length) : conjugatesOf t :=
    ⟨normalized e (s.get i),by
      obtain ⟨x,hx⟩ := isConj_iff.mp (hs _ (List.get_mem s i))
      apply isConj_iff.mpr
      exact ⟨normalized e x,by rw [← hx,map_mul,map_mul,map_inv,hn]⟩⟩
  let code (e : MulAut T) := ((e t,fun i : Fin r.length => e (r.get i)),next e)
  have hi : Function.Injective code := by
    intro e g he
    have ht : e t = g t := congrArg (fun z => z.1.1) he
    have heq : Set.EqOn e.toMonoidHom g.toMonoidHom {x | x ∈ r ++ s} := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
        exact congrArg (fun z => z.1.2 i) he
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
        have hw : (rep (e t)).symm (e (s.get i)) = (rep (g t)).symm (g (s.get i)) :=
          congrArg (fun z => (z.2 i).val) he
        rw [ht] at hw
        exact (rep (g t)).symm.injective hw
    have hc := MonoidHom.eqOn_closure heq
    rw [show Subgroup.closure {x | x ∈ r ++ s} = ⊤ from h] at hc
    exact MulEquiv.ext fun x => hc (Subgroup.mem_top _)
  have hc := Nat.card_le_card_of_injective code hi
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_coe_set_eq] using hc

variable [IsSimpleGroup T]

theorem IndexPays.aut (h : IndexPays f t b) (ht : t ≠ 1)
    (hf : f.range ≠ ⊥) {r : List H} (hr : listGroup r = ⊤) (hl : r.length ≤ k) :
    Nat.card (MulAut T) ≤ Nat.card T ^ (1+k+b) := by
  obtain ⟨s,hs,hg,hb⟩ := h.extend ht hf hr
  refine (aut_mixed _ _ hg hs).trans ?_
  rw [List.length_map,pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos hl)) hb

theorem IndexPays.small_aut (h : IndexPays f t b) (ht : t ≠ 1)
    (hf : f.range ≠ ⊥) {r : List H} (hr : listGroup r = ⊤) (hl : r.length ≤ k)
    (ho : Nat.card T ≤ (Scales.mk d).P ^ a) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ (a * (1+k+b)) := by
  rw [pow_mul]
  exact (h.aut ht hf hr hl).trans (Nat.pow_le_pow_left ho _)

end GI.Simple
