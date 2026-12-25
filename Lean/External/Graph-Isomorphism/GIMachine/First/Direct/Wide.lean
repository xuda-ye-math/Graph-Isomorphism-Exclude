module

public import GIMachine.First.Direct.Job

@[expose] public section

/-!
# The first nonabelian job is wide

Transitivity puts every row under the same parent. The roster bijection
conjugates the child image to the original row image, so the two image
orders and the two degrees coincide.
-/

namespace GI.RAM.First.Direct

open Tables GI.Faithful

section Layer

variable {n m : ℕ} {H : Type} [Group H] {ρ : RightAction H (Fin n)}
    {σ : RightAction H (Fin m)} (p : Layer ρ σ) (a : Fin m)
    (one : ∀ b, b = a)

include one in
theorem all_points : (p.children a).points = List.finRange n :=
  List.filter_eq_self.mpr (fun i _ => decide_eq_true (one (p.parent i)))

def rows (one : ∀ b, b = a) : (p.children a).Index ≃ Fin n :=
  finCongr ((congrArg List.length (all_points p a one)).trans List.length_finRange)

theorem rows_eq (one : ∀ b, b = a) (i : (p.children a).Index) :
    rows p a one i = (p.children a).atRow i := by
  apply Fin.ext
  change i.val = ((p.children a).points[i.val]'i.isLt).val
  simp only [all_points p a one,List.getElem_finRange]
  rfl

theorem conjugate (one : ∀ b, b = a) (g : σ.stabilizer a) :
    (rows p a one).permCongr ((p.children a).action.toPerm g) = ρ.toPerm g.val := by
  apply Equiv.ext
  intro i
  obtain ⟨j,rfl⟩ := (rows p a one).surjective i
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,rows_eq,rows_eq]
  exact (p.children a).equivariant j g⁻¹

include one in
theorem cardinality :
    Nat.card (p.children a).action.toPerm.range = Nat.card ρ.toPerm.range := by
  let f := (rows p a one).permCongr
  have maps (u : (p.children a).action.toPerm.range) : f u.val ∈ ρ.toPerm.range := by
    obtain ⟨g,hg⟩ := u.property
    exact ⟨g.val,(conjugate p a one g).symm.trans (congrArg f hg)⟩
  let F := fun u => (⟨f u.val,maps u⟩ : ρ.toPerm.range)
  apply Nat.card_congr (Equiv.ofBijective F ?_)
  constructor
  · intro u v huv
    exact Subtype.ext (f.injective (congrArg Subtype.val huv))
  · intro z
    obtain ⟨g,hg⟩ := z.property
    have fix : g ∈ σ.stabilizer a := one (σ.act a g)
    let u : σ.stabilizer a := ⟨g,fix⟩
    exact ⟨⟨_,u,rfl⟩,Subtype.ext ((conjugate p a one u).trans hg)⟩

end Layer

variable {d s : ℕ} {G : Type} [Group G] {R : Numbered d s G} {t : Tables.Input G}
    (x : Residual R t 10) (F : Fixed.First (Fixed.task x).image)
    (ha : ¬IsMulCommutative F.U)

theorem singleton (b : Fin (job x F ha).layer.count) : b = (job x F ha).a :=
  (job x F ha).layer.unique_parent ((Fixed.task x).first_transitive F) b _

theorem points : (job x F ha).children.points = List.finRange x.degree :=
  all_points (job x F ha).p (job x F ha).a (singleton x F ha)

theorem degree : (job x F ha).degree = x.degree :=
  (congrArg List.length (points x F ha)).trans List.length_finRange

theorem order :
    Nat.card (job x F ha).action.toPerm.range = Nat.card x.action.toPerm.range :=
  cardinality (job x F ha).p (job x F ha).a (singleton x F ha)

theorem wide : (job x F ha).Wide (R := R) t 10 :=
  ⟨x.large.trans_eq (degree x F ha).symm,x.order.trans_eq (order x F ha).symm⟩

end GI.RAM.First.Direct
