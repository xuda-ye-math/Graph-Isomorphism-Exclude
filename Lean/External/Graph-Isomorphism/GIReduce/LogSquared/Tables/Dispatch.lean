module

public import GIReduce.LogSquared.Tables.Recognized
public import GIReduce.LogSquared.Tables.ShortBase

@[expose] public section

/-!
# Dispatch on an actual listed simple group

If the group order fits the leaf budget, a short conjugacy class
supplies a faithful action. The classical scan is needed only when
both the width and the group-order tests fail.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables GI.LogSquared.Models

variable {T : Type} [Group T] [Finite T] [DecidableEq T] [IsSimpleGroup T] [Group.IsPerfect T]
    {n B E d : ℕ} (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n)

def distinct {X : Type} [DecidableEq X] (A : Listing X) : Listing X :=
  ⟨A.elements.dedup,fun x => List.mem_dedup.mpr (A.all x)⟩

omit [Group T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem distinct_size : (distinct D).elements.length = Nat.card T :=
  (CoverTable.mk D.elements.dedup (distinct D).all (List.nodup_dedup _)).length

omit [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T] in
include i in
theorem orbit_size (ht : τ.Transitive) : n ≤ Nat.card T := by
  have h := Nat.card_le_card_of_surjective (τ.act i) (ht i)
  rwa [Nat.card_fin] at h

abbrev Found (D : Listing T) :=
  {a : GI.LogSquared.Models.Answer (distinct D).elements.length //
    Verified (distinct D).elements a.1 a.2}

variable (main : CFSG) (ha : ¬ Simple.NaturalAlternating T) (hd : EmbedsSym d T)
    (hc : d^orderPower ≤ B) (ht : τ.Transitive) (hn : B < n)

def model : Found D := by
  have hv := scan_spec main ha (distinct D).all (distinct_size D)
  cases he : GI.LogSquared.Models.scan (distinct D).elements with
  | none =>
    rw [he] at hv
    have hu : Cheap T := hv
    exact False.elim (hn.not_ge ((orbit_size τ i ht).trans ((hu hd).trans hc)))
  | some a =>
    rw [he] at hv
    exact ⟨a,hv⟩

def within (he : Nat.card T ≤ E) : Refinement τ i B E :=
  ShortBase.within D τ i main hd hc he

def dispatch (more : E < Nat.card T → Found D → Refinement τ i B E) :
    Refinement τ i B E :=
  if h : (distinct D).elements.length ≤ E then
    within D τ i main hd hc ((distinct_size D).ge.trans h)
  else
    more (lt_of_not_ge (fun he => h ((distinct_size D).le.trans he)))
      (model D τ i main ha hd hc ht hn)

end GI.LogSquared.Star
