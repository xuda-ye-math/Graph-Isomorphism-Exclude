module

public import GITheory.Group.Height.Alignment.Independent

@[expose] public section

/-!
# Height of the main projection and the position action

The index action is paid for by every row witness. In the main quotient
of a late row the index kernel acts by signs modulo the support product.
One abelian step fits below the price of the supported simple group.
-/

namespace GI.Height.Alignment

open Simple Subgroup Function

variable {G T I : Type} [Group G] [Finite G] [Group T] [Finite T]
    [IsSimpleGroup T] [Group.IsPerfect T] [Finite I] {W : Subgroup G} [W.Normal]
    {p : I → W →* T} {a j : ℕ} (r : Proper.Row p)

include r

omit [Finite T] in
theorem position_budget [Nonempty I] (hp : ∀ i, Paid j (p i)) :
    price T + height (indexPerm r.equiv).range ≤ j := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have ht := (hp i).1
  have hb : At (j-price T) (indexPerm r.equiv).range := by
    let f := indexPerm r.equiv
    apply residual.bot.mp
    rw [← residual.map _ f.rangeRestrict_surjective,Subgroup.map_eq_bot_iff,f.ker_rangeRestrict]
    intro g hg
    apply MonoidHom.mem_ker.mpr
    exact Equiv.Perm.ext fun k => (r.position g k k).mpr (Controls.mem (paid_iff.mp (hp k)).2 hg)
  have := height.le_iff.mpr hb
  omega

theorem signs (ho : IsMulCommutative (Outer T)) (h : At a (indexPerm r.equiv).range) :
    At (1+a) (Main W ⧸ innerImage W) := by
  let K := (indexPerm r.equiv).ker
  let f := (QuotientGroup.mk' (innerImage W)).comp (mainMap W)
  have hf : Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hw : W ≤ f.ker := fun x hx =>
    (QuotientGroup.eq_one_iff _).mpr (mem_map_of_mem (mainMap W) hx)
  have hc : centralizer (W : Set G) ≤ f.ker := by
    intro x hx
    rw [MonoidHom.mem_ker,show f = _ from rfl,MonoidHom.comp_apply,
      show mainMap W x = 1 from (QuotientGroup.eq_one_iff _).mpr hx,map_one]
  have hu : At a (G ⧸ K) := h.equiv (QuotientGroup.quotientKerEquivRange _).symm
  apply residual.bot.mp
  rw [← residual.map _ hf,Subgroup.map_eq_bot_iff]
  apply (residual.le (residual.lifted_bound K hu 1)).trans
  rintro _ ⟨x,hx,rfl⟩
  apply kill_inner r.equiv f hw hc
  apply inner_of_coordinates (fixedMap r.equiv x)
  intro i
  exact MonoidHom.mem_ker.mp (residual.kills (f := (outerCoordinate i).comp (fixedMap r.equiv))
    At.abelian hx)

theorem main_price (hc : center W = ⊥) (ho : IsMulCommutative (Outer T))
    (ht : ¬ TypeI T) (hp : 2 ≤ price T) :
    height (Main W) ≤ price T + height (indexPerm r.equiv).range := by
  let a := height (indexPerm r.equiv).range
  let m := price T + a - 1
  have he : price T + a = m+1 := by unfold m; omega
  have ha : At a (indexPerm r.equiv).range := height.at_height _
  have hh (i : I) : Paid (m+1) (p i) := by
    refine ⟨by omega,(indexPerm r.equiv).ker,inferInstance,?_,?_⟩
    · exact (ha.equiv (QuotientGroup.quotientKerEquivRange _).symm).mono (by omega)
    intro g hg
    have hi : indexPerm r.equiv g i = i := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) i
    exact ⟨fun x hx => ((r.position _ _ _).mp hi x).mpr hx,fun h => (ht h).elim⟩
  let u := (mainMap W).subgroupMap W
  have hu : Surjective u := (mainMap W).subgroupMap_surjective W
  have hi : Injective u := fun _ _ h => inner_injective hc (congrArg Subtype.val h)
  change height (Main W) ≤ price T + a
  rw [he,height.le_iff]
  apply Witness.at_succ (F := innerImage W)
  apply Detected.witness _ ((signs r ho ha).mono (by omega))
  intro z _ hn
  obtain ⟨x,rfl⟩ := hu z
  obtain ⟨i,hx⟩ : ∃ i, p i x ≠ 1 := by
    by_contra! h
    exact hn ((congrArg u (r.separate x h)).trans (map_one u))
  obtain ⟨q,hq⟩ := Simple.descend u hu (p i) ((u.ker_eq_bot hi).le.trans bot_le)
  have hsur : Surjective q := by
    intro y
    obtain ⟨v,rfl⟩ := r.onto i y
    exact ⟨u v,hq v⟩
  have hpaid : Paid (m+1) (q.comp u) := (MonoidHom.ext hq : q.comp u = p i).symm ▸ hh i
  have : (W.map (mainMap W)).Normal := innerImage_normal W
  exact ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,q,hsur,
    Paid.descend (mainMap W) (QuotientGroup.mk'_surjective _) hpaid,fun he => hx ((hq x).symm.trans he)⟩

end GI.Height.Alignment
