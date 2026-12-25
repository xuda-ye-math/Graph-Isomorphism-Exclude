module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Letters
public import GIReduce.Bound.Ordinary.Elementary.Available

@[expose] public section

/-!
# Recognition charges on the exposed simple factor

Count the actual list of trial elements for the order screen, the
short generator and commutator list, and the second three-cycle
search on a positive answer. The large cutoff occurs only in bounds.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Tables GI.Tables.Fixed.Recognition GI.Height.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

attribute [local instance] image_decidable

variable (i : w.Index)

def detectionCount :=
  let D := w.imageDomain i
  let l := w.imageGenerators i
  match Detect.degree? (D.order l) (Fintype.card (w.exposedFactor i).X + 2) with
  | none => 0
  | some v => (Detect.trials D l (w.imageGenerators_eq i) v).data.length

def markerCount :=
  let D := w.imageDomain i
  let l := w.imageGenerators i
  let hl := w.imageGenerators_eq i
  match h : Detect.recognize D l hl with
  | none => 0
  | some v =>
    let hV := (Detect.recognize_iff D l hl).mp h
    (locate D l hl (d := v) ⟨v,hV.1,le_rfl,hV.2⟩).listed

private theorem listing_comparison {v : ℕ} (hv : v ≤ Fintype.card (w.exposedFactor i).X + 2) :
    listingBound v (Fintype.card (w.exposedFactor i).X) ≤
      listingBound (Fintype.card P + 2) (Fintype.card P) := by
  have he := (w.exposedFactor i).degree
  apply (listingBound_mono (hv.trans (Nat.add_le_add_right he 2))).trans
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ he) _) _

theorem detectionCount_bound :
    w.detectionCount i ≤ listingBound (Fintype.card P + 2) (Fintype.card P) := by
  unfold detectionCount
  dsimp only
  split
  · exact Nat.zero_le _
  rename_i v h
  exact (Detect.trials _ _ _ _).bound.trans (w.listing_comparison i (Detect.degree_spec h).2.1)

theorem markerCount_bound :
    w.markerCount i ≤ listingBound (Fintype.card P + 2) (Fintype.card P) := by
  unfold markerCount
  dsimp only
  split
  · exact Nat.zero_le _
  rename_i v h
  exact (locate _ _ _ _).bound.trans (w.listing_comparison i (Detect.recognize_le _ _ _ h))

def recognitionFee :=
  (trials (w.imageGenerators i)).length + (w.detectionCount i + w.markerCount i)

def recognitionPower := max 25 (max (7*cutoff) (7*4) + 1 + 1) + 1

theorem recognition_bound {n : ℕ} (hz : N.Bounds n) : w.recognitionFee i ≤ n ^ recognitionPower := by
  have h₁ := (by decide : 4 ≤ 16).trans hz.large
  have h₂ := (by decide : 2 ≤ 4).trans h₁
  have hx := Nat.pow_le_pow_left hz.degree 2
  rw [← pow_mul] at hx
  have hg : (w.imageGenerators i).length ≤ n ^ 12 := by
    rw [imageGenerators,liftedGenerators,Transport.asMembers,List.length_map,List.length_map,
      List.length_attach]
    exact (w.factorGens_length i).trans hx
  have hd : Fintype.card P + 2 + 2 ≤ n^7 := by
    rw [Nat.add_assoc]
    exact Size.plus h₂ hz.degree (Size.one h₁)
  have hl : listingBound (Fintype.card P + 2) (Fintype.card P) ≤
      n ^ (max (7*cutoff) (7*4) + 1) := by
    have hm := Nat.pow_le_pow_left hd cutoff
    have hk := Nat.pow_le_pow_left (Size.mul (Size.one h₂) hz.degree) 4
    rw [← pow_mul] at hm hk
    exact Size.plus h₂ hm hk
  rw [recognitionFee,Fixed.Recognition.trials_length]
  exact Size.plus h₂ (Size.plus h₂ hg (Size.mul hg hg))
    (Size.add h₂ ((w.detectionCount_bound i).trans hl) ((w.markerCount_bound i).trans hl))

end GI.Vector.Affine.Job.Seed
