module

public import GITheory.Group.Height.Detection

@[expose] public section

/-!
# Restricting the ambient map to a layer

Pull a paid quotient back through a surjection of ambient groups.
The restriction to the layer need not be onto. Its normal image
ensures that any nontrivial simple test remains onto.
-/

namespace GI.Height

open Function Subgroup

variable {G H T : Type} [Group G] [Group H] [Group T] {F : Subgroup G}
    {E : Subgroup H} {f : G →* H} {j : ℕ}

def restrict (f : G →* H) (h : F ≤ E.comap f) : F →* E :=
  (f.comp F.subtype).codRestrict E fun x => h x.property

variable [F.Normal] [E.Normal]

theorem restrict_commute (h : F ≤ E.comap f) (g : G) (x : F) :
    restrict f h (MulAut.conjNormal g x) = MulAut.conjNormal (f g) (restrict f h x) := by
  apply Subtype.ext
  change f (g*x.val*g⁻¹) = f g * f x.val * (f g)⁻¹
  rw [map_mul,map_mul,map_inv]

omit [E.Normal] in
theorem restrict_normal (hf : Surjective f) (h : F ≤ E.comap f) :
    (restrict f h).range.Normal := by
  have he : (restrict f h).range = (F.map f).subgroupOf E := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,congrArg Subtype.val hx⟩,
      fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,Subtype.ext he⟩⟩
  have := (inferInstance : F.Normal).map f hf
  rw [he]
  infer_instance

theorem Controls.pull {p : E →* T} {d : G} (hc : Controls p (f d))
    (h : F ≤ E.comap f) : Controls (p.comp (restrict f h)) d := by
  constructor
  · intro x hx
    rw [MonoidHom.comp_apply,restrict_commute]
    exact hc.kernel _ hx
  intro hi
  obtain ⟨s,hs⟩ := hc.inner hi
  exact ⟨s,fun x => by rw [MonoidHom.comp_apply,restrict_commute,hs]; rfl⟩

variable [Finite G] [Finite H]

omit [Finite G] in
theorem At.comap (hf : Surjective f) (h : At j (H ⧸ E)) :
    At j (G ⧸ E.comap f) := by
  let q := (QuotientGroup.mk' E).comp f
  have he : (E.comap f) = q.ker := by
    ext g
    exact (QuotientGroup.eq_one_iff (f g)).symm
  exact h.equiv ((QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective q
      ((QuotientGroup.mk'_surjective E).comp hf))).symm

theorem Paid.pull {p : E →* T} (hp : Paid j p) (hf : Surjective f)
    (h : F ≤ E.comap f) : Paid j (p.comp (restrict f h)) := by
  obtain ⟨ht,D,hn,ha,hc⟩ := hp
  exact ⟨ht,D.comap f,hn.comap _,ha.comap hf,fun _ hg => (hc _ hg).pull h⟩

theorem Witness.restrict (hw : Witness j E) (hf : Surjective f)
    (h : F ≤ E.comap f) (x : F) (hx : x ∈ _root_.commutator F)
    (hne : f x.val ≠ 1) :
    ∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T) (_ : Group.IsPerfect T)
      (p : F →* T), Surjective p ∧ Paid (j+1) p ∧ p x ≠ 1 := by
  let q := GI.Height.restrict f h
  have hm : q x ∈ _root_.commutator E := Subgroup.map_derivedSeries_le_derivedSeries q 1 ⟨x,hx,rfl⟩
  have hn : q x ≠ 1 := fun e => hne (congrArg Subtype.val e)
  obtain ⟨T,a,b,c,d,p,hp,hh,he⟩ := hw.detected _ hm hn
  refine ⟨T,a,b,c,d,p.comp q,?_,hh.pull hf h,he⟩
  have hu := ((restrict_normal hf h).map p hp).eq_bot_or_eq_top.resolve_left (fun hbot =>
    he ((q.range.map_eq_bot_iff.mp hbot) ⟨x,rfl⟩))
  intro t
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := (show t ∈ q.range.map p from hu.symm ▸ mem_top t)
  exact ⟨y,hy⟩

end GI.Height


