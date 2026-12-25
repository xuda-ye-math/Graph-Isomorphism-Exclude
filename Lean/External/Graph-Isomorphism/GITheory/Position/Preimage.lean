module

public import GITheory.Position.Weight

@[expose] public section

/-!
# Nested perfect lifts

Choose a least normal lift inside the preimage of each perfect subgroup.
The lifts respect inclusion. In particular a perfect subgroup contained
in several point stabilizers lifts inside every one of their lifts.
-/

noncomputable section
namespace GI.Position

variable {G T H : Type*} [Group G] [Group T] [Group H] {p : G →* T}

theorem Lift.least [Group.IsPerfect T] (L : Lift p)
    (K : Subgroup G) [K.Normal] (h : K.map p = ⊤) : L.J ≤ K :=
  (L.minimal (L.J ⊓ K) inferInstance (Simple.map_inf p _ _ L.onto h) inf_le_left).trans inf_le_right

theorem Lift.small [Finite G] [IsSimpleGroup T] [Group.IsPerfect T] [Finite H]
    (L : Lift p) (q : L.J →* H) (h : Nat.card H < Nat.card T) (x : L.J) : q x = 1 := by
  by_contra hn
  obtain ⟨f,hf,_⟩ := L.quotient q ⟨x,hn⟩
  exact h.not_ge ((Nat.card_le_card_of_surjective f hf).trans q.range.card_le_card_group)

variable [Finite G] (hp : Function.Surjective p)

def liftAt (V : Subgroup T) : Lift (p.subgroupComap V) :=
  Classical.choice (exists_lift (p.subgroupComap_surjective V hp))

def over (V : Subgroup T) : Subgroup G :=
  (liftAt hp V).J.map (V.comap p).subtype

theorem over_le (V : Subgroup T) : over hp V ≤ V.comap p := Subgroup.map_subtype_le _

theorem over_perfect (V : Subgroup T) [Group.IsPerfect V] : Group.IsPerfect (over hp V) := by
  have := (liftAt hp V).perfect
  exact perfect_map _ _

theorem over_image (V : Subgroup T) : (over hp V).map p = V := by
  rw [over, Subgroup.map_map,
    show p.comp (V.comap p).subtype = V.subtype.comp (p.subgroupComap V) from rfl,
    ← Subgroup.map_map, (liftAt hp V).onto, Subgroup.map_top, V.subtype_range]

theorem over_mono {V W : Subgroup T} [Group.IsPerfect V] (h : V ≤ W) :
    over hp V ≤ over hp W := by
  let i := Subgroup.inclusion (Subgroup.comap_mono (f := p) h)
  let K := (liftAt hp W).J.comap i
  have hn : K.Normal := (liftAt hp W).normal.comap i
  have hs : K.map (p.subgroupComap V) = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨x,hx,he⟩ := (show t.val ∈ (over hp W).map p from
      (over_image hp W).symm ▸ h t.property)
    have hxv : x ∈ V.comap p := Subgroup.mem_comap.mpr (he.symm ▸ t.property)
    refine ⟨⟨x,hxv⟩,?_,Subtype.ext he⟩
    obtain ⟨y,hy,rfl⟩ := hx
    exact hy
  have he := (liftAt hp V).least K hs
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨i x,he hx,rfl⟩

end GI.Position
