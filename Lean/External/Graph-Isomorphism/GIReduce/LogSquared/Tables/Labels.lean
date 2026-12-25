module

public import GIReduce.LogSquared.Tables.Outer
public import GIReduce.Table.Fixed.Merge.Order

@[expose] public section

/-!
# Computing outer labels from the original row action

List the row image, not the presenting group. Filter this list to
obtain the transitive subgroup and deduplicate the cosets to number
the outer orbit.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (hg : GammaHat d L) (rels : List G) (hr : listGroup rels = μ.ker)
variable (ρ : RightAction G (Fin n)) (N : Node ρ.toPerm.range)

def imageList : Listing ρ.toPerm.range where
  elements := (Image.all ρ R.gens R.generated).map ρ.toPerm.rangeRestrict
  all := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy,h⟩ := Image.all_cover ρ R.gens R.generated x
    refine List.mem_map.mpr ⟨y,hy,Subtype.ext ?_⟩
    change ρ.toPerm y = ρ.toPerm x
    apply inv_inj.mp
    ext i : 1
    rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply]
    exact h i

theorem image_length : (imageList R ρ).elements.length = Nat.card ρ.toPerm.range := by
  rw [imageList,List.length_map,Image.all_length]

def partList : Listing N.group :=
  let := N.test
  let l := (imageList R ρ).elements
  { elements := (l.filter (fun x => decide (x ∈ N.group))).attachWith (· ∈ N.group)
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    all := by
      intro x
      rw [List.mem_attachWith]
      exact List.mem_filter.mpr ⟨(imageList R ρ).all _,decide_eq_true x.property⟩ }

theorem part_length : (partList R ρ N).elements.length ≤ Nat.card ρ.toPerm.range := by
  unfold partList
  simp only [List.length_attachWith]
  exact (List.length_filter_le _ _).trans (image_length R ρ).le

def labels := N.action (imageList R ρ) ρ.toPerm.rangeRestrict

def origin := N.point (imageList R ρ) 1

abbrev groupAt := (labels R ρ N).stabilizer (origin R ρ N)

theorem stabilizes (g : G) : g ∈ groupAt R ρ N ↔ ρ.toPerm.rangeRestrict g ∈ N.group := by
  rw [groupAt,RightAction.mem_stabilizer,labels,origin,Node.move,one_mul,Node.point_eq,
    inv_one,mul_one]

def restricted : groupAt R ρ N →* N.group :=
  (ρ.toPerm.rangeRestrict.comp (groupAt R ρ N).subtype).codRestrict N.group
    (fun g => (stabilizes R ρ N g.val).mp g.property)

def onRows : RightAction N.group (Fin n) :=
  RightAction.ofPerm (ρ.toPerm.range.subtype.comp N.group.subtype)

theorem row_action : ρ.comap (groupAt R ρ N).subtype =
    (onRows ρ N).comap (restricted R ρ N) := by
  ext i g : 3
  change ρ.act i g.val = (ρ.toPerm g.val)⁻¹ i
  rw [RightAction.inv_toPerm_apply]

end GI.LogSquared.Star
