module

public import GIReduce.Table.Primitive.Reduction

@[expose] public section

/-!
# An exact exhaustive implementation of the residual primitive operation

Run the image search with the factorial bound, then combine all branches
using one-block requests. This discharges correctness unconditionally at
the reduction level. The resulting cost estimate depends on a factorial,
so no polynomial price for this implementation is asserted here.
-/

namespace GI.Tables

open GI.Faithful

namespace Image

variable {H : Type} [Group H] {q : ℕ} (ρ : RightAction H (Fin q))

theorem range_card : Nat.card ρ.toPerm.range ≤ q.factorial := by
  have he := Nat.card_le_card_of_injective ρ.toPerm.range.subtype
    ρ.toPerm.range.subtype_injective
  rwa [Nat.card_perm, Nat.card_fin] at he

theorem range_le {l : List H} (h : Covers ρ l) :
    Nat.card ρ.toPerm.range ≤ l.length := by
  let S := (l.map ρ.actEquiv).toFinset
  have hi : (ρ.toPerm.range : Set (Equiv.Perm (Fin q))) ⊆ S := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨r, hr, he⟩ := h z⁻¹
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, Equiv.Perm.ext he⟩)
  have hm := Set.ncard_mono hi
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at hm
  apply le_trans hm
  simpa only [List.length_map] using List.toFinset_card_le (l.map ρ.actEquiv)

end Image

namespace Residual

variable {G : Type} [Group G] {d s k : ℕ} {R : Numbered d s G}
    {t : Tables.Input G} (x : Residual R t k)

def factorial := (x.p.children x.a).points.length.factorial

def enumeration := Image.list (x.p.children x.a).action
  (Layer.stabilizerList R x.target x.a) x.factorial

theorem succeeds : x.enumeration.isSome :=
  Option.isSome_iff_exists.mpr (Image.complete _ _ (Image.range_card _))

def lifts := x.enumeration.get x.succeeds

theorem covered : x.lifts.length ≤ x.factorial ∧
    Image.Covers (x.p.children x.a).action x.lifts :=
  Image.covers _ _ (Layer.stabilizerList_exact R x.a) (Option.some_get x.succeeds).symm

theorem exceeds_cap : limit R t k < x.lifts.length :=
  lt_of_lt_of_le x.order (Image.range_le _ x.covered.2)

def scanWork :=
  Bounded.work (Image.action (x.p.children x.a).action) 1
    (Layer.stabilizerList R x.target x.a) x.factorial

theorem scan_bound : x.scanWork ≤
    Bounded.reserve x.factorial (Layer.stabilizerList R x.target x.a).length :=
  Bounded.work_le _ _ _ (Nat.factorial_pos _) le_rfl

variable (r : Rates) (hd : 1 ≤ d)

def exhaustive : One.Dialogue r R t :=
  .charge (x.scanWork * t.measure R ^ r.operation)
    (x.p.listed R x.a x.c x.u r t hd x.lifts)

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem exhaustive_exact (hv : x.Valid) (h : Orbit.Valid f (x.exhaustive r hd)) :
    Exact ((x.exhaustive r hd).run f) x.solutions ∧
      Compact s ((x.exhaustive r hd).run f) :=
  ⟨x.p.listed_exact R x.a x.c x.u r t hd f x.lifts hv.1 x.covered.2 h,
    x.p.listed_compact R x.a x.c x.u r t hd f x.lifts⟩

theorem exhaustive_within (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (x.exhaustive r hd)
      ⟨Bounded.reserve x.factorial (Layer.stabilizerList R x.target x.a).length *
         t.measure R ^ r.operation +
        (x.factorial * (s ^ 2 + 1) * t.measure R ^ r.operation +
        x.factorial * ((x.n + 1) * t.measure R ^ (15 + r.operation))),
        x.factorial * x.n, t.measure R ^ 13⟩ := by
  have he := x.p.listed_within R x.a x.c x.u r t hd f x.lifts hc
  have hl := x.covered.1
  exact Charges.raise (Charges.charge _ he)
    (Nat.add_le_add (Nat.mul_le_mul_right _ x.scan_bound) (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
      (Nat.mul_le_mul_right _ hl))) (Nat.mul_le_mul_right _ hl) le_rfl

end Residual

namespace PrimitiveService

variable (r : Rates) {d : ℕ} (hd : 1 ≤ d) (k : ℕ)

def exhaustive : PrimitiveService r d k where
  expand _ _ x := x.exhaustive r hd

theorem exhaustive_correct : (exhaustive r hd k).Correct :=
  fun _ _ x f hv h => x.exhaustive_exact r hd f hv h

theorem exhaustive_reduction_correct : ((exhaustive r hd k).reduction hd).Correct :=
  (exhaustive r hd k).reduction_correct hd (exhaustive_correct _ _ _)

end PrimitiveService

end GI.Tables
