module

public import GITheory.Table.BoundedWork
public import GITheory.Group.Services.FactorList

@[expose] public section

/-!
# A bounded search for the relative index of two subgroups

Let H act on cosets of K without listing the ambient group. The
orbit of K has cardinality [H : H ∩ K]. No normality or restriction on
the ambient order is needed. Equality on the domain needs only a
membership test in K.
-/

namespace GI.Faithful.Relative

open GI.Sift GI.Tables

variable {G : Type} [Group G] (K H : Subgroup G)

def action : RightAction G (G ⧸ K) where
  act x g := g⁻¹ • x
  act_one x := by rw [inv_one,one_smul]
  act_mul x g h := by rw [mul_inv_rev,mul_smul]

def origin := (QuotientGroup.mk (1 : G) : G ⧸ K)

theorem image (g : G) : (action K).act (origin K) g = QuotientGroup.mk g⁻¹ := by
  change (QuotientGroup.mk (g⁻¹ * 1) : G ⧸ K) = _
  rw [mul_one]

theorem same (g h : G) :
    (action K).act (origin K) g = (action K).act (origin K) h ↔ g * h⁻¹ ∈ K := by
  rw [image,image,QuotientGroup.eq,inv_inv]

theorem stabilizer : (action K).stabilizer (origin K) = K := by
  ext g
  rw [RightAction.mem_stabilizer]
  simpa only [RightAction.act_one,inv_one,mul_one] using same K g 1

def includeClass : H ⧸ K.subgroupOf H → G ⧸ K :=
  Quotient.lift (fun g : H => QuotientGroup.mk g.val) fun a b h => by
    apply QuotientGroup.eq.mpr
    exact (QuotientGroup.leftRel_apply (s := K.subgroupOf H) (x := a) (y := b)).mp h

theorem includeClass_injective : Function.Injective (includeClass K H) := by
  intro x y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  intro h
  apply QuotientGroup.eq.mpr
  exact (QuotientGroup.eq (s := K) (a := a.val) (b := b.val)).mp h

variable [DecidableEq (G ⧸ K)] (s : List G) {cap : ℕ}

theorem stage [Finite G] (m : ℕ) :
    (stages (action K) (origin K) s m).length ≤ K.relIndex (listGroup s) := by
  rw [← reached_card]
  apply reached_bound _ _ _ (includeClass K (listGroup s))
  intro g hg
  refine ⟨QuotientGroup.mk (⟨g,hg⟩ : listGroup s)⁻¹,?_⟩
  rw [image]
  rfl

theorem complete [Finite G] (h : K.relIndex (listGroup s) ≤ cap) :
    ∃ l, Bounded.representatives (action K) (origin K) s cap = some l :=
  Bounded.representatives_complete fun m => (stage K s m).trans h

theorem necessary {l : List G}
    (h : Bounded.representatives (action K) (origin K) s cap = some l) :
    K.relIndex (listGroup s) ≤ cap := by
  classical
  obtain ⟨hc,ht⟩ := Bounded.representatives_valid h
  let Z := (listGroup s) ⧸ K.subgroupOf (listGroup s)
  let f := fun i : Fin l.length => (action K).act (origin K) (l.get i)
  have hf (y : Z) : ∃ i, f i = includeClass K (listGroup s) y := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨r,hr,he⟩ := ht.complete _ ((listGroup s).inv_mem g.property)
    obtain ⟨i,rfl⟩ := List.get_of_mem hr
    rw [image K g.val⁻¹,inv_inv] at he
    exact ⟨i,he⟩
  choose i hi using hf
  have hinj : Function.Injective i := by
    intro y z he
    apply includeClass_injective K (listGroup s)
    rw [← hi,← hi,he]
  exact (Nat.card_le_card_of_injective i hinj).trans ((Nat.card_fin _).le.trans hc)

end GI.Faithful.Relative
