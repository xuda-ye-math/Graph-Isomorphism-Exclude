module

public import GITheory.Bound.Linked.Stage

@[expose] public section

/-!
# Localizing actions on the next ball

Every part touching the old ball is silent in the enlarged top
kernel. Localizing at a new part therefore fixes the entire old
ball. By containment, the lift is still in the current subgroup.
-/

namespace GI.Faithful.Linked.Linkage

variable {G Q I X P C : Type*} [Group G] [Group Q] [DecidableEq P] [Fintype I]
    {S : System G Q I X} {A : Parts S.rows P} {i : I} {r : ℕ}
    {H : Subgroup (S.isotropy i)} {a : X → C} [DecidablePred (· ∈ S.fiber i)]
    (L : Linkage (S := S) A a) (R : A.Reached S i r H a)

include R in
theorem stage_silent {g : H} (hg : (A.stage S i r H).top g = 1) :
    ∀ p ∈ A.touch (A.ball i r), g.val.val ∈ L.silent p := by
  obtain ⟨ht,hf⟩ := (S.tags_ker _ _ _).mp hg
  exact L.silent_ball i r ht hf (R.preserves g ht hf)

include R in
theorem stage_fixes {g : H} (hg : (A.stage S i r H).top g = 1)
    {p : P} (hp : g.val.val ∈ L.silent p) :
    ∀ x ∈ (A.stage S i r H).fiber p, (A.stage S i r H).points.act x g = x := by
  rintro x ⟨j,hj,rfl,hx⟩
  refine (L.trivial j _ ((S.tags_ker _ _ _).mp hg).1).mp ?_ x hx
  intro q hq
  rcases A.old_or_owner hj hq with ho | he
  · exact L.stage_silent R hg q ho
  exact he ▸ hp

include R in
theorem localize (p : P) {g : H} (hg : (A.stage S i r H).top g = 1) :
    ∃ h : H, (A.stage S i r H).top h = 1 ∧ g.val.val*h.val.val⁻¹ ∈ L.silent p ∧
      ∀ q, q ≠ p → h.val.val ∈ L.silent q := by
  by_cases hp : p ∈ A.touch (A.ball i r)
  · refine ⟨1,map_one _,?_,fun q _ => (L.silent q).one_mem⟩
    simpa only [Subgroup.coe_one,inv_one,mul_one] using L.stage_silent R hg p hp
  obtain ⟨h,ht,hs,hq⟩ := L.split p _ ((S.tags_ker _ _ _).mp hg).1
  have hf : ∀ j ∈ A.ball i r, ∀ x ∈ S.fiber j, S.points.act x h = x := by
    intro j hj
    apply (L.trivial j h ht).mp
    intro q hm
    exact hq q fun he => hp (he ▸ (A.mem_touch _ q).mpr ⟨j,hj,hm⟩)
  have hi : h ∈ S.isotropy i := by
    change S.rows.act i (S.top h) = i
    rw [ht,S.rows.act_one]
  exact ⟨⟨⟨h,hi⟩,R.contains _ ht hf⟩,(S.tags_ker _ _ _).mpr ⟨ht,hf i (A.root _ _)⟩,hs,hq⟩

include L R in
theorem independent : (A.stage S i r H).Independent := by
  intro p g hg
  obtain ⟨h,ht,hs,hq⟩ := L.localize R p hg
  refine ⟨h,⟨ht,?_⟩,?_⟩
  · rintro x ⟨q,hne,hx⟩
    exact L.stage_fixes R ht (hq q hne) x hx
  intro x hx
  have he := L.stage_fixes R (g := g*h⁻¹) (by rw [map_mul,map_inv,hg,ht,inv_one,mul_one])
    (p := p) hs x hx
  rw [RightAction.act_mul] at he
  simpa only [RightAction.inv_act] using
    congrArg (fun y => (A.stage S i r H).points.act y h) he

end GI.Faithful.Linked.Linkage
