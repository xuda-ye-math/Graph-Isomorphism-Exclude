module

public import GITheory.Group.Height.Weight

@[expose] public section

/-!
# Removing an arbitrary simple quotient

Compare the proposed quotient with the first quotient in the series.
Equal kernels remove the first factor. Otherwise the maps restrict
surjectively to each other's kernels, and the common kernel supplies
the remaining series in either order.
-/

namespace GI.Height.Weight

universe u

variable {A : Type*} [AddCommMonoid A] {w : Weight.{u} A}
    {G T U : Type u} [Group G] [Group T] [Group U] {a b : A}

theorem Tally.peel (h : w.Tally G a) [IsSimpleGroup U]
    (q : G →* U) (hq : Function.Surjective q) :
    ∃ b, w.Tally q.ker b ∧ a = b + w.get U := by
  induction h with
  | nil =>
    obtain ⟨x,y,he⟩ := hq.nontrivial
    exact (he (Subsingleton.elim x y)).elim
  | @step G H T _ _ _ _ i p hi hp he a rest ih =>
    by_cases hle : p.ker ≤ q.ker
    · have hk := kernel_maximal p q hp hq hle
      let e : T ≃* U := (QuotientGroup.quotientKerEquivOfSurjective p hp).symm.trans
        ((QuotientGroup.quotientMulEquivOfEq hk).trans
          (QuotientGroup.quotientKerEquivOfSurjective q hq))
      exact ⟨a,rest.transport ((MonoidHom.ofInjective hi).trans
        (MulEquiv.subgroupCongr (he.trans hk))),by rw [w.congr e]⟩
    let r := q.comp i
    have hr : Function.Surjective r := by
      have hv := independent p q hq hle
      rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range] at hv
      rw [← MonoidHom.range_eq_top,show r = _ from rfl,MonoidHom.range_comp,he,hv]
    have hp' := independent q p hp (fun hk => hle (kernel_maximal q p hq hp hk).symm.le)
    obtain ⟨c,hc,hca⟩ := ih r hr
    let f : r.ker →* q.ker := (i.comp r.ker.subtype).codRestrict q.ker (fun z => z.property)
    have hf : Function.Injective f :=
      fun _ _ e => Subtype.ext (hi (congrArg (fun z : q.ker => z.val) e))
    have he' : f.range = (p.comp q.ker.subtype).ker := by
      ext z
      constructor
      · rintro ⟨y,rfl⟩
        show i y.val ∈ p.ker
        rw [← he]
        exact ⟨y.val,rfl⟩
      intro hz
      have hz' : z.val ∈ i.range := he.symm ▸ (show z.val ∈ p.ker from hz)
      obtain ⟨y,hy⟩ := hz'
      have hy' : y ∈ r.ker := show i y ∈ q.ker from hy.symm ▸ z.property
      exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩
    exact ⟨_,.step f _ hf hp' he' hc,by rw [hca,add_right_comm]⟩

theorem Tally.unique (h : w.Tally G a) (t : w.Tally G b) : a = b := by
  induction h generalizing b with
  | nil => exact t.zero.symm
  | step i p hi hp he _ ih =>
    obtain ⟨c,hc,rfl⟩ := t.peel p hp
    exact congrArg (· + _) (ih (hc.transport
      ((MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr he)).symm))

variable (w)

noncomputable def total (G : Type u) [Group G] [Finite G] : A :=
  Classical.choose (w.exists_tally G)

theorem tally (G : Type u) [Group G] [Finite G] : w.Tally G (w.total G) :=
  Classical.choose_spec (w.exists_tally G)

theorem total_congr [Finite G] [Finite T] (e : G ≃* T) : w.total G = w.total T :=
  ((w.tally G).transport e).unique (w.tally T)

theorem total_zero (G : Type u) [Group G] [Finite G] [Subsingleton G] : w.total G = 0 :=
  (w.tally G).zero

theorem total_simple (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] :
    w.total T = w.get T := by
  obtain ⟨a,ha,he⟩ := (w.tally T).peel (MonoidHom.id T) Function.surjective_id
  have : Subsingleton (MonoidHom.id T).ker := by
    rw [MonoidHom.ker_id]
    infer_instance
  rwa [ha.zero,zero_add] at he

end GI.Height.Weight
