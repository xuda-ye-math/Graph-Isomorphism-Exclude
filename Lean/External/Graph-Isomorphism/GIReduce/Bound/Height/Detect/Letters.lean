module

public import GIReduce.Bound.Height.Detect.Orbit

@[expose] public section

/-!
# Reconstructing and certifying candidate letters

Apply the profile construction to a bounded conjugacy class.
The resulting sets need not be points. A nontrivial short orbit of
one such set is the positive certificate. In the alternating case
a three-cycle gives the genuine moving-letter profiles.
-/

namespace GI.Height.Compute.Detect

open Sift Tables.Fixed.Recognition

variable {G : Type} [Group G] {v : ℕ}

def rename : RightAction G (Finset G) where
  act p g := Sample.rename g⁻¹ p
  act_one p := by
    ext t
    rw [Sample.rename,Finset.mem_map_equiv]
    change ((1 : G)⁻¹⁻¹ * t * 1⁻¹) ∈ p ↔ t ∈ p
    simp
  act_mul p g h := by
    ext t
    simp only [Sample.rename,Finset.mem_map_equiv]
    change ((g*h)⁻¹⁻¹ * t * (g*h)⁻¹) ∈ p ↔ g⁻¹⁻¹ * (h⁻¹⁻¹ * t * h⁻¹) * g⁻¹ ∈ p
    simp only [inv_inv,mul_inv_rev,mul_assoc]

variable [DecidableEq G]

def classes (s : List G) (g : G) (m : ℕ) : List G :=
  ((bounded (conjugate G) g s m m).getD []).map ((conjugate G).act g)

theorem classes_length (s : List G) (g : G) (m : ℕ) : (classes s g m).length ≤ m := by
  rw [classes,List.length_map]
  cases h : bounded (conjugate G) g s m m with
  | none => exact Nat.zero_le _
  | some l =>
    obtain ⟨hl,rfl⟩ := (bounded_some _ _ _ _).mp h
    exact hl

def tracks (l : List G) (a b c : G) :=
  ∀ t ∈ l, Apart t c → Apart t (b * a * b⁻¹) → Apart t a

instance (l : List G) (a b c : G) : Decidable (tracks l a b c) := by
  unfold tracks
  infer_instance

def points (l : List G) :=
  let pairs := (l ×ˢ l).filter fun p => decide (p.1 * p.2 ≠ p.2 * p.1)
  (pairs.map fun p => l.toFinset.filter (tracks l p.1 p.2)).dedup

def labels (s : List G) (g : G) (v : ℕ) := points (classes s g (v ^ 3))

theorem labels_length (s : List G) (g : G) (v : ℕ) : (labels s g v).length ≤ v ^ 6 := by
  unfold labels points
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_product,show 6 = 3 + 3 from rfl,pow_add]
  exact Nat.mul_le_mul (classes_length _ _ _) (classes_length _ _ _)

theorem recover (z : Sample G v) : labels z.generators z.marker v = z.points := by
  have hl := z.length
  rw [Sample.triples,List.length_map] at hl
  rw [labels,classes,(bounded_some _ _ _ _).mpr ⟨hl,rfl⟩]
  rfl

def test (s : List G) (v : ℕ) (g : G) :=
  (labels s g v).any fun p => smallOrbit rename p s v

variable (s : List G) (hs : listGroup s = ⊤)

include hs in
theorem test_sound [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]
    (hv : 5 ≤ v) (he : 2 * Nat.card G = v.factorial) {g : G} (h : test s v g) :
    Nonempty (G ≃* alternatingGroup (Fin v)) := by
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
  exact orbit_sound rename p s hs hv he hp

include hs in
theorem test_complete (hv : 9 ≤ v) (e : G ≃* alternatingGroup (Fin v))
    {g : G} (hg : (e g).val.IsThreeCycle) : test s v g := by
  let z : Sample G v := ⟨s,hs,g,v,hv,le_rfl,e,hg⟩
  have u : z.Model e := ⟨hv,le_rfl,hg⟩
  have : Nontrivial (Fin v) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (Fin v)
  obtain ⟨a,_,_,ha⟩ := GI.Alternating.separates (by rw [Nat.card_fin]; omega) hxy
  obtain ⟨b,rfl⟩ := e.surjective a
  let p := z.profile e y
  have hm : p ∈ labels s g v := (recover z).symm ▸ (u.represented _).mpr ⟨y,rfl⟩
  have hmove : rename.act p b⁻¹ ≠ p := by
    change Sample.rename b⁻¹⁻¹ (z.profile e y) ≠ z.profile e y
    rw [inv_inv,u.transported]
    exact fun he => ha (u.distinguish he)
  have hcover (a : G) : ∃ i, z.profile e i = rename.act p a := ⟨_,(u.transported y a⁻¹).symm⟩
  exact List.any_eq_true.mpr ⟨p,hm,orbit_accept rename p s hs hmove _ hcover⟩

end GI.Height.Compute.Detect


