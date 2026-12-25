module

public import GITheory.Auxiliary.SingleExponential.Coloring.Strip

@[expose] public section

/-!
# One common paint for every small projection

On each nonlarge primitive block use a distinguishing paint for the
whole setwise stabilizer. Other blocks are left blank. The same alphabet
is used on all blocks. Because the block kernel fixes each block
setwise, one simultaneous test suffices.
-/

namespace GI.Auxiliary.SingleExponential.Coloring.Towers

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} [Fintype X] [DecidableEq X]
  {J K : Subgroup (Perm X)} {b : Finset (Finset X)} (T : Towers J b)

include T in
theorem combine (v : ∀ s : b, Paint s.val) :
    ∃ c : Paint X, cost c = ∑ s : b, cost (v s) ∧
      ∀ s (x : s.val), c x.val = v s x := by
  classical
  let c (x : X) :=
    if h : ∃ s : b, x ∈ s.val then v h.choose ⟨x,h.choose_spec⟩ else []
  have hc (s : b) (x : s.val) : c x.val = v s x := by
    have h : ∃ s : b, x.val ∈ s.val := ⟨s,x.property⟩
    have he : h.choose = s := Subtype.ext
      (T.separate _ h.choose.property _ s.property x.val h.choose_spec x.property)
    let y : h.choose.val := ⟨x.val,h.choose_spec⟩
    rw [show c x.val = v h.choose y from dite_eq_left h]
    exact (show ∀ (t : b) (z : t.val), t = s → z.val = x.val → v t z = v s x from
      by rintro _ _ rfl e; rw [Subtype.ext e]) _ _ he rfl
  refine ⟨c,?_,hc⟩
  unfold cost
  rw [← Finset.sum_subset
    (Finset.subset_univ ((Finset.univ : Finset b).biUnion Subtype.val))
    (fun x _ hx => by
      have hn : ¬∃ s : b, x ∈ s.val := fun ⟨s,h⟩ =>
        hx (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,h⟩)
      rw [show c x = [] from dite_eq_right hn]; rfl),Finset.sum_biUnion T.disjoint]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_attach s.val (fun x => (c x).length),Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun x _ => congrArg List.length (hc s x)

def Major (J : Subgroup (Perm X)) (s : Finset X) : Prop :=
  1024 ≤ Fintype.card s ∧ alternatingGroup s ≤ localGroup J s

def remaining : Subgroup (Perm X) where
  carrier := {g | g ∈ T.kernel ∧ ∀ s : b, ¬ Major J s.val → ∀ x ∈ s.val, g x = x}
  one_mem' := ⟨T.kernel.one_mem,fun _ _ _ _ => rfl⟩
  mul_mem' {g h} hg hh := ⟨T.kernel.mul_mem hg.1 hh.1,fun s hne x hx => by
    rw [Perm.mul_apply,hh.2 s hne x hx,hg.2 s hne x hx]⟩
  inv_mem' {g} hg := ⟨T.kernel.inv_mem hg.1,fun s hne x hx =>
    g.symm_apply_eq.mpr (hg.2 s hne x hx).symm⟩

omit [Fintype X] in
theorem remaining_le : T.remaining ≤ T.kernel := fun _ h => h.1

omit [Fintype X] in
theorem remaining_normal : (T.remaining.subgroupOf T.kernel).Normal := by
  refine ⟨fun g hg k => ⟨(k*g*k⁻¹).property,fun s hn x hx => ?_⟩⟩
  have hu := (T.mem_kernel.mp (T.kernel.inv_mem k.property)).2 s
  change k.val (g.val (k.val.symm x)) = x
  exact (congrArg k.val (hg.2 s hn _ ((hu x).mpr hx))).trans (k.val.apply_symm_apply x)

theorem small : ∃ c : Paint X, cost c ≤ 98 * Fintype.card X ∧
    T.kernel ⊓ oriented c ≤ T.remaining := by
  classical
  have hh (s : b) : ∃ v : Paint s.val, cost v ≤ 98 * s.val.card ∧
      (¬ Major J s.val → Distinguishing (localGroup J s.val) v) := by
    by_cases he : Major J s.val
    · exact ⟨fun _ => [],by simp [cost],fun h => False.elim (h he)⟩
    obtain ⟨v,hv,hd⟩ := primitive (T.atom _ s.property).primitive he
    rw [Fintype.card_coe] at hv
    exact ⟨v,hv,fun _ => hd⟩
  choose v hv hd using hh
  obtain ⟨c,hc,he⟩ := T.combine v
  refine ⟨c,?_,fun g hg => ⟨hg.1,fun s hs x hx => ?_⟩⟩
  · rw [hc]
    refine (Finset.sum_le_sum (fun s _ => hv s)).trans ?_
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ T.size
  obtain ⟨hj,hr⟩ := T.mem_kernel.mp hg.1
  let k : Primitive.setwise J s.val := ⟨g,hj,fun y => (hr s y).symm⟩
  let u := Primitive.restrict J s.val k
  have hu : u = 1 := hd s hs _ ⟨k,rfl⟩ fun y =>
    ((he s (u y)).symm.trans (preserves hg.2 y.val)).trans (he s y)
  exact congrArg Subtype.val (DFunLike.congr_fun hu (⟨x,hx⟩ : s.val))

theorem cut (hK : K ≤ T.kernel) (h : Simulates T.kernel K (400*Fintype.card X)) :
    Simulates T.remaining (K ⊓ T.remaining) (200*Fintype.card X) ∧
      (T.remaining ≤ K → T.kernel ≤ K) := by
  obtain ⟨c,hc,hl⟩ := T.small
  constructor
  · intro d hd g hg
    obtain ⟨k,hk,hs⟩ := h (blend c d) (by rw [blend_cost]; omega) g (T.remaining_le hg)
    obtain ⟨hs,ht⟩ := blend_le _ _ hs
    have hm := hl (show k⁻¹*g ∈ T.kernel ⊓ oriented c from
      ⟨T.kernel.mul_mem (T.kernel.inv_mem (hK hk)) (T.remaining_le hg),hs⟩)
    exact ⟨k,⟨hk,recover hg hm⟩,ht⟩
  intro hr g hg
  obtain ⟨k,hk,hs⟩ := h c (by omega) g hg
  have hm := hl (show k⁻¹*g ∈ T.kernel ⊓ oriented c from
    ⟨T.kernel.mul_mem (T.kernel.inv_mem (hK hk)) hg,hs⟩)
  simpa using K.mul_mem hk (hr hm)

end GI.Auxiliary.SingleExponential.Coloring.Towers
