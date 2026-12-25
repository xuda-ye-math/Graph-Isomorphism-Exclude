module

public import GIReduce.Bound.Height.Meeting.Cuts

@[expose] public section

/-!
# The independent common denominator

We divide each local image by its selected residual or by the
trivial group. The direct product of these kernels is normal in
the entire enlarged cover. Conjugation by every element of that
cover transports the corresponding intrinsic row factors.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

def record : x.P.read.ker →* ∀ i, T.Child i :=
  MonoidHom.pi fun i => (QuotientGroup.mk' (T.removed i)).comp
    ((Pi.evalMonoidHom x.Source i).comp (Copies.rows x.P))

theorem record_iff (y : x.P.read.ker) :
    y ∈ T.record.ker ↔ ∀ i, Copies.rows x.P y i ∈ T.removed i := by
  rw [MonoidHom.mem_ker,funext_iff]
  exact forall_congr' fun _ => QuotientGroup.eq_one_iff _

def denominator : Subgroup x.P.hull := T.record.ker.map x.P.read.ker.subtype

theorem denominator_le : T.denominator ≤ x.P.read.ker := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

theorem denominator_iff (y : x.P.read.ker) :
    y.val ∈ T.denominator ↔ ∀ i, Copies.rows x.P y i ∈ T.removed i := by
  rw [← T.record_iff]
  constructor
  · rintro ⟨z,hz,he⟩
    exact (Subtype.ext he : z = y) ▸ hz
  exact fun h => ⟨y,h,rfl⟩

theorem move (g : x.P.hull) (i : Fin k) :
    (T.removed i).map (Copies.move x.P g i).toMonoidHom =
      T.removed (x.P.rows (x.P.read g) i) := by
  rw [removed,removed,← T.stable,← T.flags]
  split
  · exact residual.map _ (Copies.move x.P g i).surjective _
  exact Subgroup.map_bot _

instance denominator_normal : T.denominator.Normal := by
  constructor
  rintro _ ⟨y,hy,rfl⟩ g
  refine ⟨MulAut.conjNormal g y,(T.record_iff _).mpr ?_,rfl⟩
  intro i
  obtain ⟨j,rfl⟩ := (x.P.rows (x.P.read g)).surjective i
  rw [Copies.move_rows,← T.move]
  exact ⟨_,(T.record_iff _).mp hy j,rfl⟩

abbrev Target := x.P.hull ⧸ T.denominator

abbrev quotient : x.P.hull →* T.Target := QuotientGroup.mk' T.denominator

theorem lifted_one (a : G) :
    T.quotient (x.P.lift a) = 1 ↔
      ∃ z : x.P.top.ker, z.val = a ∧ ∀ i, x.P.original.coordinate i z ∈ T.removed i := by
  refine (QuotientGroup.eq_one_iff (x.P.lift a)).trans ?_
  constructor
  · intro ha
    let z : x.P.top.ker := ⟨a,T.denominator_le ha⟩
    refine ⟨z,rfl,fun i => ?_⟩
    rw [← Copies.prior x.P z]
    exact (T.denominator_iff (x.P.prior z)).mp ha i
  rintro ⟨z,rfl,hz⟩
  exact (T.denominator_iff (x.P.prior z)).mpr fun i => by rw [Copies.prior]; exact hz i

theorem rel_iff (a b : G) :
    T.Rel a b ↔ T.quotient (x.P.lift a) = T.quotient (x.P.lift b) := by
  rw [Rel,← T.lifted_one,map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one]

end GI.Faithful.Linked.Presented.Cuts
