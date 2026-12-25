module

public import Isomorphism.First.Caller.Factor.Interface
public import Isomorphism.First.Caller.Adjusted.Block
public import GIMachine.First.Cap.Header

@[expose] public section

/-!
# A common size for the primitive selector

The original image reserve pays for the scale and, after squaring,
the larger threshold used to choose the first normal factor. The
new stabilizer presentation has at most the square of the faithful
degree many columns. It need not occur in the original packet.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.RAM GI.Tables
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p b a N : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}

def span (R : Numbered d p G) (t : Tables.Input G) :=
  2 + d + t.measure R + limit R t 10

theorem generators (xs : List (Equiv.Perm (Fin b))) (hn : 2 ≤ N)
    (hb : b+1 ≤ N) (hl : xs.length ≤ b^2) :
    (Codec.nat.put b ++ (Codec.permutation b).list.put xs).length ≤ N^6 := by
  have h := Size.list (Codec.permutation b) xs hn
    (hl.trans (Nat.pow_le_pow_left (show b ≤ N by omega) _)) (by decide : 1 ≤ 2)
    (fun g _ => Size.permutation hb g)
  rw [List.length_append,Codec.nat_length]
  exact Size.plus hn (Size.one hb) h

variable (x : Tables.Residual R t 10) (F : Fixed.First (Fixed.task x).image)

theorem degree : x.degree+1 ≤ span R t := by
  have hs : x.degree ≤ t.rows := (x.p.count_le _).trans x.rows
  have ht := t.header R
  unfold span
  omega

theorem minimum (R : Numbered d p G) (t : Tables.Input G) : 16 ≤ span R t := by
  have := t.min_measure R
  unfold span
  omega

theorem adjust_size (hx : x.Valid) :
    (adjustOutput x).length + 2 ≤ (span R t)^28 := by
  let M := span R t
  have h₀ : 16 ≤ M := minimum R t
  have h₁ : M ≤ M^2 := Nat.le_self_pow (by decide) _
  have hp : p+1 ≤ M := by have := t.header R; unfold M span; omega
  have hb : x.degree+1 ≤ M := degree x
  have h₂ : p^2 ≤ M^2 := Nat.pow_le_pow_left (by omega) _
  change _ ≤ M^(2*14)
  rw [Nat.pow_mul]
  refine le_trans (show (adjustOutput x).length + 2 ≤ 16+(adjustOutput x).length by omega) ?_
  apply Size.packet _ (h₀.trans h₁) (hp.trans h₁) (hb.trans h₁)
  · change (columns _ _).length ≤ _
    rw [columns,List.length_map]
    exact x.scope.length.trans h₂
  intro i j z hz
  change ((x.restricted i j).map (GeneratorCoset.project _)) = some z at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  change (y.generators.map _).length ≤ _
  rw [List.length_map]
  exact ((x.restricted_small hx.2 i j y hy).trans h₂).trans (Nat.le_self_pow (by decide) _)

theorem image_size : (imageData (Fixed.task x).image).length ≤ (span R t)^6 := by
  apply generators (b := (Fixed.task x).image.b) _ ((by decide : 2 ≤ 16).trans (minimum R t)) (degree x)
  rw [List.length_map]
  exact (Fixed.task x).image.length

theorem first_size : (firstData F).length + 2 ≤ (span R t)^28 := by
  have h := minimum R t
  have h₀ : 2 ≤ span R t := by omega
  have h₁ : (firstData F).length ≤ (span R t)^6 := by
    apply generators (b := (Fixed.task x).image.b) _ h₀ (degree x)
    rw [List.length_map]
    exact F.length
  exact (Size.plus h₀ h₁ (Size.one h₀)).trans (Nat.pow_le_pow_right (by omega) (by decide))

def header : First.Cap.Data := ⟨d,t.measure R,imageData (Fixed.task x).image⟩

theorem scale (R : Numbered d p G) (t : Tables.Input G) : (Scales.mk d).P ≤ limit R t 10 := by
  change _ ≤ (Scales.mk d).P^11 * (t.measure R)^11
  have ht := t.min_measure R
  exact (Nat.le_self_pow (by decide : 11 ≠ 0) _).trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (by omega)))

theorem header_size :
    (header x).query.length + (Scales.mk d).P + 1 ≤ (span R t)^28 := by
  have h := minimum R t
  have h₀ : 2 ≤ span R t := by omega
  have h₁ : d+1 ≤ span R t := by unfold span; omega
  have h₂ : t.measure R+1 ≤ span R t := by unfold span; omega
  have h₃ : (Scales.mk d).P + 1 ≤ span R t := by have := scale R t; unfold span; omega
  rw [header,First.Cap.Data.query,First.Cap.Data.suffix,List.length_append,List.length_append,
    Codec.nat_length,Codec.nat_length,Nat.add_assoc _ (Scales.mk d).P 1]
  have he := Size.plus h₀ (Size.one h₁) (Size.plus h₀ (Size.one h₂) (image_size x))
  exact (Size.plus h₀ he (Size.one h₃)).trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem threshold_size :
    Fixed.SplitWork.threshold (Fixed.task x).image + 2 ≤ (span R t)^28 := by
  have h := minimum R t
  have h₀ : 2 ≤ span R t := by omega
  have h₁ : Fixed.SplitWork.threshold (Fixed.task x).image ≤ (limit R t 10)^2 := by
    have hm := t.min_measure R
    change (Scales.mk d).P^14 * (t.measure R)^14 ≤ ((Scales.mk d).P^11 * (t.measure R)^11)^2
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos (by decide))
      (Nat.pow_le_pow_right (by omega) (by decide))
  have h₂ := h₁.trans (Nat.pow_le_pow_left (show limit R t 10 ≤ span R t by unfold span; omega) _)
  exact (Size.plus h₀ h₂ (Size.one h₀)).trans (Nat.pow_le_pow_right (by omega) (by decide))

end GI.Graph.FirstPlans.Frame.Layers.Primitive
