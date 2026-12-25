module

public import GIReduce.Bound.Solvable.Characteristic
public import GIMachine.First.Atom.Prime.Power
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Recovering the characteristic without computing the section order

On a nontrivial elementary section the characteristic is the first
positive exponent sending all upper generators into the lower subgroup.
The search stops at the degree of the original permutation cover.
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer Formula First First.Image

section

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

def vanish (k : ℕ) :=
  listGroup (U.gens.map (fun x => J.cover.group.subtype x ^ k)) ≤
    listGroup (B.gens.map J.cover.group.subtype)

theorem vanish_iff (k : ℕ) :
    vanish B U k ↔ ∀ x ∈ U.gens, x ^ k ∈ B.group := by
  rw [vanish,listGroup_map,B.generated,listGroup,Subgroup.closure_le]
  constructor
  · intro h x hx
    have := h (show J.cover.group.subtype x ^ k ∈ (U.gens.map
      (fun g => J.cover.group.subtype g ^ k) : List (Perm J.degree)) from List.mem_map_of_mem hx)
    rw [← map_pow] at this
    exact (Subgroup.mem_map_iff_mem J.cover.group.subtype_injective).mp this
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [← map_pow]
    exact Subgroup.mem_map_of_mem _ (h x hx)

theorem power_iff (x : J.cover.group) (hx : x ∈ U.gens) (k : ℕ) :
    x ^ k ∈ B.group ↔
      (B.image U ⟨x,U.generated ▸ (show x ∈ listGroup U.gens from Subgroup.subset_closure hx)⟩)^k = 1 := by
  have h : B.cover.project.ker = B.group := B.cover.ker_project
  have heq : x ^ k ∈ B.group ↔ B.cover.project x ^ k = 1 := by
    rw [← map_pow,← MonoidHom.mem_ker,h]
  refine heq.trans ?_
  constructor
  · intro he
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    exact he
  · intro he
    have hp := congrArg Subtype.val he
    rw [Subgroup.coe_pow] at hp
    exact hp

variable (v : B.VectorLayer U)

include v in
theorem vanish_characteristic : vanish B U (B.characteristic U) :=
  (vanish_iff B U _).mpr fun x hx => (power_iff B U x hx _).mpr (v.powers _)

include v in
theorem characteristic_le {k : ℕ} (hk : k ≠ 0) (h : vanish B U k) :
    B.characteristic U ≤ k := by
  obtain ⟨x,hx,hn⟩ : ∃ x ∈ U.gens, x ∉ B.group := by
    by_contra! he
    apply v.strict.not_ge
    rw [← U.generated,listGroup,Subgroup.closure_le]
    exact fun _ hg => he _ hg
  have h₁ := mt (power_iff B U x hx 1).mpr (by rwa [pow_one])
  rw [pow_one] at h₁
  have h₂ := (power_iff B U x hx k).mp ((vanish_iff B U k).mp h x hx)
  have h₃ := (v.prime.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one
    (v.powers (B.image U ⟨x,U.generated ▸ (show x ∈ listGroup U.gens from
      Subgroup.subset_closure hx)⟩)))).resolve_left (mt orderOf_eq_one_iff.mp h₁)
  have hd := orderOf_dvd_of_pow_eq_one h₂
  rw [h₃] at hd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd

include v in
theorem characteristic_eq :
    Parent.locate (J.degree+1) (fun k => if k = 0 then 0 else bit (vanish B U k)) 1 =
      B.characteristic U := by
  refine Parent.locate_first ⟨_,Nat.lt_succ_of_le v.small⟩ ?_ ?_
  · rw [ite_eq_right v.prime.ne_zero]
    exact bit_true (vanish_characteristic B U v)
  · intro j hj
    split
    · decide
    · exact fun he => hj.not_ge (characteristic_le B U v ‹_› ((bit_eq _).mp he))

end

variable {α : Type} {Γ : Context α} {d : α → ℕ} {J : ∀ a, TopBase (d a)}
    (B U : ∀ a, Slice (J a))

theorem vanish_num {k : α → ℕ} (hn : Num Γ (fun a => (J a).degree))
    (hB : PermList Γ (fun a => (B a).gens.map (J a).cover.group.subtype))
    (hU : PermList Γ (fun a => (U a).gens.map (J a).cover.group.subtype))
    (hk : Num Γ k) : Num Γ (fun a => bit (vanish (B a) (U a) (k a))) := by
  let l := fun a => (U a).gens
  let f := fun a => (J a).cover.group.subtype
  let m := fun a => (l a).length
  have rows := Atom.Probe.entries (l := l) (f := fun a => f a) hU hn
  have raised := rows.power (hn.liftFin m) (hk.liftFin m)
  have out := Atom.Probe.mapTables (l := l) (fun a x => f a x ^ k a)
    (Atom.Probe.count (l := l) (f := fun a => f a) hU) raised
  exact out.included hB hn

theorem characteristic_num (v : ∀ a, (B a).VectorLayer (U a))
    (hn : Num Γ (fun a => (J a).degree))
    (hB : PermList Γ (fun a => (B a).gens.map (J a).cover.group.subtype))
    (hU : PermList Γ (fun a => (U a).gens.map (J a).cover.group.subtype)) :
    Num Γ (fun a => (B a).characteristic (U a)) := by
  have test := vanish_num (J := fun z : α × ℕ => J z.1)
    (fun z => B z.1) (fun z => U z.1) hn.lift (Word.lift hB) (Word.lift hU) (Num.index Γ)
  have step := (Num.index Γ).iteEq (Num.const _ 0) (Num.const _ 0) test
  exact (Atom.Prime.locate (hn.add (Num.const _ 1)) step (Num.const _ 1)).congr
    fun a => characteristic_eq (B a) (U a) (v a)

end GI.RAM.QuarticProjection.Inflation.Linear
