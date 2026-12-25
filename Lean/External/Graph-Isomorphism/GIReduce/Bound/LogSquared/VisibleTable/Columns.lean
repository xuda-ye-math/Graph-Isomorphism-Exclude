module

public import GIReduce.Bound.LogSquared.VisibleTable.Letters
public import GITheory.Table.Label.Kernel

@[expose] public section

/-!
# Both label columns factor through two copies of the visible quotient
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Decode
variable {x : Joint.Section k s H} (z : LettersFactor x) (hk : 5 ≤ k) (hx : 1 < x.degree)

theorem column_fixed (g : x.acting) (hg : g.val ∈ x.B) :
    g ∈ (Labels.column z hk hx).points.toPerm.ker := by
  let : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  let : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
  change g ∈ (Letters.points z.large (x.conjugation z.coordinates)).toPerm.ker
  rw [Letters.kernel,MonoidHom.mem_ker]
  change Simple.conjugation z.coordinates (QuotientGroup.mk' x.B g.val) = 1
  rw [show QuotientGroup.mk' x.B g.val = 1 from (QuotientGroup.eq_one_iff _).mpr hg,map_one]

def pairMap (x : Joint.Section k s H) : x.pairs →* (H ⧸ x.B) × (H ⧸ x.B) :=
  let q := (QuotientGroup.mk' x.B).comp x.acting.subtype
  (q.prodMap q).comp (Pair.group x.D x.L).subtype

theorem both_fixed : (pairMap x).ker ≤ (Labels.columns z hk hx).points.toPerm.ker := by
  intro g hg
  have hf : ∀ i : Fin 2, (Column.projection x i g).val ∈ x.B := by
    have he := MonoidHom.mem_ker.mp hg
    intro i
    apply (QuotientGroup.eq_one_iff _).mp
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  let A := Labels.column z hk hx
  apply (A.both.ker_iff_fixed g).mpr
  intro j
  obtain ⟨i,a,rfl⟩ := Columns.exists_tag j
  rw [Column.both,Columns.act]
  rw [(A.points.ker_iff_fixed _).mp (column_fixed z hk hx _ (hf i))]

theorem extra_bound (hg : GammaHat d (H ⧸ x.B)) :
    GammaHat d (Labels.columns z hk hx).extra.group := by
  let ρ := (Labels.columns z hk hx).points.toPerm
  have hr : (pairMap x).ker ≤ ρ.rangeRestrict.ker := by
    rw [ρ.ker_rangeRestrict]
    exact both_fixed z hk hx
  obtain ⟨φ,ho,_⟩ := Simple.descend_range (pairMap x) _ ρ.rangeRestrict_surjective hr
  exact GammaHat.of_surjective φ ho ((Wreath.product_class hg hg).subgroup _)

end GI.LogSquared.Wide.VisibleTable
end
