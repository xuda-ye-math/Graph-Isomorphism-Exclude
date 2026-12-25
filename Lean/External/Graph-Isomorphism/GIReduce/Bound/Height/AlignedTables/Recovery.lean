module

public import GIReduce.Bound.Height.AlignedTables.Center
public import GIReduce.Bound.Height.Meeting.Cuts

@[expose] public section

/-!
# Exact recovery after one ordinary intersection

Filter the first coset by agreement of the top and of the conjugation
actions with some point of the second coset. An ordinary intersection
modulo the common residuals then suffices. Only the second coset needs
the linked recovery argument, and it can be left unfiltered.
-/

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Height.Alignment Subgroup

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

def Agree (g h : G) : Prop :=
  ∃ z : x.P.top.ker, z.val = g*h⁻¹ ∧ ∀ i, x.P.original.coordinate i z ∈
    centralizer (T.removed i : Set (x.Source i))

theorem agree_refl (g : G) : T.Agree g g :=
  ⟨1, (mul_inv_cancel g).symm, fun i => by erw [map_one]; exact one_mem _⟩

theorem rel_refl (g : G) : T.Rel g g :=
  ⟨1, (mul_inv_cancel g).symm, fun i => by erw [map_one]; exact one_mem _⟩

variable {K : Type} [Group K] {R : Fin k → Type} [∀ i, Group (R i)]
    (L : Links K R) (f : ∀ i, x.Source i →* R i)

/-- Link information retained by a coset on the common group. -/
structure Profile (Z : Set G) : Prop where
  aligned : L.Aligned f T.level
  active : ∀ i, L.Selected i → T.select i = true
  centered : ∀ i, L.Selected i → center (residual (T.level i) (x.Source i)) = ⊥
  test : ∀ (b : G), b ∈ Z → ∀ z : x.P.top.ker,
    z.val*b ∈ Z ↔ (fun i => x.P.original.coordinate i z) ∈ L.restricted f

namespace Profile

variable {T L f} {Z : Set G} (h : T.Profile L f Z)

include h

theorem recover {g b w : G} (hb : b ∈ Z) (hw : w ∈ Z)
    (hr : T.Rel g b) (ha : T.Agree g w) : g ∈ Z := by
  obtain ⟨v,hv,hv'⟩ := hr
  obtain ⟨u,hu,hu'⟩ := ha
  let y := u⁻¹*v
  have hy : y.val*b = w := by
    change (u.val⁻¹*v.val)*b = w
    rw [hu,hv]
    group
  have hy' := (h.test b hb y).mp (hy.symm ▸ hw)
  let t : L.restricted f := ⟨_,hy'⟩
  have hd (i : Fin k) (hi : L.Selected i) :
      T.removed i = residual (T.level i) (x.Source i) := by
    rw [removed,ite_eq_left (h.active i hi)]
  have he : v.val*b = g := by rw [hv,inv_mul_cancel_right]
  rw [← he, h.test b hb v]
  refine h.aligned.pure t _ (fun i hi => hd i hi ▸ hv' i) ?_ h.centered
  intro i hi
  change x.P.original.coordinate i v * (x.P.original.coordinate i (u⁻¹*v))⁻¹ ∈ _
  erw [← hd i hi,map_mul,map_inv,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul]
  exact hu' i

theorem merged (Y : Set G) (A B : GeneratorCoset G)
    (ha : A.solutions = {g | g ∈ Y ∧ ∃ w ∈ Z, T.Agree g w}) (hb : B.solutions = Z) :
    T.mergedSet A B = Y ∩ Z := by
  ext g
  change (g ∈ A.solutions ∧ ∃ b ∈ B.solutions, T.Rel g b) ↔ g ∈ Y ∧ g ∈ Z
  rw [ha,hb]
  constructor
  · rintro ⟨⟨hg,w,hw,hgw⟩,b,hb',hgb⟩
    exact ⟨hg,h.recover hb' hw hgb hgw⟩
  rintro ⟨hg,hz⟩
  exact ⟨⟨hg,g,hz,T.agree_refl g⟩,g,hz,T.rel_refl g⟩

end Profile
end GI.Faithful.Linked.Presented.Cuts
