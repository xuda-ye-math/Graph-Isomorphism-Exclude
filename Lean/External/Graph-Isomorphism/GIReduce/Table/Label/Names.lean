module

public import GIReduce.Table.Label.Worker

@[expose] public section

/-!
# Membership and transport in named subgroups

With generators for P, the elements sending P x to P y form
(x⁻¹ P x) x⁻¹ y. We conjugate the supplied generators explicitly.
The only intersection here imposes this transporter on one old cell.
-/

namespace GI.Tables.Label.Name

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H) {P : Subgroup H} (p : Name P)

abbrev member : DecidablePred (· ∈ P) := fun x =>
  decidable_of_iff (Fibers.member S.base p.gens x = true)
    ((Fibers.member_spec S.base p.gens x).trans (by rw [p.generated]))

def move (x y : H) : Answer H :=
  shrink S.base (some ⟨p.gens.map (MulAut.conj x⁻¹).toMonoidHom, x⁻¹ * y⟩)

theorem move_exact (x y : H) :
    Exact (p.move S x y) {g | Same P (x * g) y} := by
  rw [Exact, move, shrink_exact]
  change RightSet (listGroup (p.gens.map (MulAut.conj x⁻¹).toMonoidHom)) (x⁻¹ * y) = _
  rw [listGroup_map, p.generated]
  ext g
  rw [mem_rightSet, Subgroup.mem_map, Set.mem_ofPred, Same]
  constructor
  · rintro ⟨z,hz,he⟩
    have h := congrArg (fun a => x * a * x⁻¹) he
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, mul_inv_rev, mul_assoc,
      mul_inv_cancel, mul_one, mul_inv_cancel_left] at h
    rwa [mul_assoc, ← h]
  · exact fun hh => ⟨x * g * y⁻¹, hh, by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]⟩

theorem move_compact (x y : H) : Compact s (p.move S x y) := shrink_compact _ _

variable (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (L : Side H I) (B : Side H J) (c : Grid H I J) (u : I × H) (v : J × H)

def cell : Cmd R r t (Answer H) :=
  S.impose r t hd [c u.1 v.1, p.move S (u.2 * L.label u.1) (v.2 * B.label v.1)]

variable (f : Replies R r t)

theorem cell_exact (T : I → J → Set H) (hc : values c u.1 v.1 = T u.1 v.1)
    (h : Valid f (p.cell S r t hd L B c u v)) :
    Exact ((p.cell S r t hd L B c u v).run f) (refined L B T P u v) := by
  have hm := p.move_exact S (u.2 * L.label u.1) (v.2 * B.label v.1)
  unfold Exact at hm ⊢
  rw [cell, show _ = _ from S.impose_exact r t hd _ f h]
  unfold values at hc
  ext g
  simp only [Listed.all, Set.mem_ofPred, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, hc, hm, refined, Set.mem_inter_iff]

theorem cell_compact : Compact s ((p.cell S r t hd L B c u v).run f) :=
  S.impose_compact _ _ _ _ _

end GI.Tables.Label.Name
