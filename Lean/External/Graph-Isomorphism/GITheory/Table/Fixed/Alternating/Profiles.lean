module

public import GITheory.Table.Fixed.Alternating.Orbit

@[expose] public section

/-!
# Reconstructing the natural points as sets of triples

A point is stored as the set of cycles moving it. Form a candidate
from every noncommuting pair, then drop duplicates. The labels from
any natural model occur bijectively in this list.
-/

namespace GI.Tables.Fixed.Recognition.Sample

open Equiv GI.Tables.Label.Decode

variable {T : Type} [Group T] {d v : ℕ} (z : Sample T d) (f : T ≃* Alt v)

structure Model : Prop where
  large : 9 ≤ v
  bound : v ≤ d
  cycle : (image f z.marker).IsThreeCycle

theorem model : ∃ v, ∃ f : T ≃* Alt v, z.Model f := by
  obtain ⟨v,hv,hd,e,he⟩ := z.witness
  exact ⟨v,e,hv,hd,he⟩

theorem apart (a b : T) : Apart (image f a) (image f b) ↔ Apart a b := by
  rw [Apart,Apart,← image_mul,← image_mul,← image_inv]
  simp only [ne_eq,(injective f).eq_iff]

theorem realises {p : Perm (Fin v)} (hp : p.IsThreeCycle) : ∃ a, image f a = p :=
  ⟨f.symm ⟨p,hp.mem_alternatingGroup⟩,congrArg Subtype.val (f.apply_symm_apply _)⟩

variable [DecidableEq T]

def tracks (a b c : T) :=
  ∀ t ∈ z.triples, Apart t c → Apart t (b * a * b⁻¹) → Apart t a

instance (a b c : T) : Decidable (z.tracks a b c) := by
  unfold tracks
  infer_instance

def point (a b : T) := z.triples.toFinset.filter (z.tracks a b)

def profile (x : Fin v) := z.triples.toFinset.filter fun t => x ∈ (image f t).support

def pairs := (z.triples ×ˢ z.triples).filter fun p => decide (p.1 * p.2 ≠ p.2 * p.1)

def points := (z.pairs.map fun p => z.point p.1 p.2).dedup

theorem nodup : z.points.Nodup := List.nodup_dedup _

theorem pair_bound : z.pairs.length ≤ d ^ 6 := by
  apply le_trans (List.length_filter_le _ _)
  rw [List.length_product,show 6 = 3 + 3 from rfl,Nat.pow_add]
  exact Nat.mul_le_mul z.length z.length

theorem mem_pairs (a b : T) :
    (a,b) ∈ z.pairs ↔ a ∈ z.triples ∧ b ∈ z.triples ∧ a * b ≠ b * a := by
  rw [pairs,List.mem_filter,List.mem_product,decide_eq_true_eq,and_assoc]

variable {z f} (u : z.Model f)

namespace Model

include u

theorem member (t : T) : t ∈ z.triples ↔ (image f t).IsThreeCycle :=
  (z.spec f u.large u.bound u.cycle).2 t

omit [DecidableEq T] in
theorem lower : 9 ≤ Fintype.card (Fin v) := by rw [Fintype.card_fin]; exact u.large

theorem identified {a b : T} (ha : a ∈ z.triples) (hb : b ∈ z.triples)
    {x : Fin v} (hx : At (image f a) (image f b) x) : z.point a b = z.profile f x := by
  apply Finset.filter_congr
  intro c hc
  rw [List.mem_toFinset] at hc
  rw [incidence u.lower ((u.member _).mp ha) ((u.member _).mp hb) ((u.member _).mp hc) hx]
  have he : image f b * image f a * (image f b)⁻¹ = image f (b * a * b⁻¹) := by
    rw [image_mul,image_mul,image_inv]
  rw [he]
  constructor
  · intro h p hp
    obtain ⟨t,rfl⟩ := realises f hp
    rw [apart,apart,apart]
    exact h t ((u.member _).mpr hp)
  intro h t ht
  have hh := h _ ((u.member _).mp ht)
  rwa [apart,apart,apart] at hh

theorem represented (p : Finset T) : p ∈ z.points ↔ ∃ x, z.profile f x = p := by
  rw [points,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    obtain ⟨ha,hb,hn⟩ := (z.mem_pairs a b).mp h
    have hn' : image f a * image f b ≠ image f b * image f a := by
      rw [← image_mul,← image_mul]
      exact fun he => hn (injective f he)
    obtain ⟨x,hx⟩ := exists_at ((u.member _).mp ha) ((u.member _).mp hb) hn'
    exact ⟨x,(u.identified ha hb hx).symm⟩
  rintro ⟨x,rfl⟩
  obtain ⟨a,b,ha,hb,hx⟩ := at_every u.lower x
  obtain ⟨g,rfl⟩ := realises f ha
  obtain ⟨h,rfl⟩ := realises f hb
  have hg := (u.member g).mpr ha
  have hh := (u.member h).mpr hb
  refine ⟨(g,h),(z.mem_pairs g h).mpr ⟨hg,hh,?_⟩,u.identified hg hh hx⟩
  intro he
  exact hx.noncommuting (by rw [← image_mul,← image_mul,he])

theorem distinguish : Function.Injective (z.profile f) := by
  intro x y he
  by_contra hn
  obtain ⟨a,ha,hx,hy⟩ := fresh u.lower {y} (by simp) (show x ∉ ({y} : Finset _) by simp [hn])
  obtain ⟨g,rfl⟩ := realises f ha
  have hg : g ∈ z.profile f x :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((u.member _).mpr ha),hx⟩
  rw [he] at hg
  exact Finset.disjoint_left.mp hy (Finset.mem_filter.mp hg).2 (Finset.mem_singleton_self _)

end Model

end GI.Tables.Fixed.Recognition.Sample
