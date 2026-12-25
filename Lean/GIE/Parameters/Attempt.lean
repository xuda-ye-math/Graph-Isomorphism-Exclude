module

public import GIE.Parameters.Screen

@[expose] public section

/-! # The raw and expanded inputs for a single attempt -/

noncomputable section
namespace GIE.Parameters

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.LogSquared.Feedback GIE.Trees GIE.Anchors
open scoped Classical

variable {b t k s : α → ℕ} {f : α → Groups.Input}

def encode (t b k : ℕ) (w : Bits) :=
  Codec.nat.put t ++ (Codec.nat.put b ++ (Codec.nat.put k ++ w))

structure Attempt where
  data : Groups.Input
  t : ℕ
  b : ℕ
  k : ℕ
  valid : Range data.order t b k

namespace Attempt

variable (u : Attempt)

def input := encode u.t u.b u.k u.data.word
def rank := score u.data.order u.t u.k
def size := space u.data.order u.rank
def expanded := Codec.nat.put (2^u.rank) ++ u.input
def ok := Successful u.data.G u.data.H u.t u.b u.k

def packet (h : u.ok) : Groups.Packet where
  r := u.data.r
  s := u.data.s
  G := u.data.G
  H := u.data.H
  plan := ⟨u.b,u.t,u.k,u.valid.bound,u.valid.fits⟩
  left := (test_iff (Nat.ne_of_gt h.first)).mp h.left
  right := (test_iff (Nat.ne_of_gt h.first)).mp h.right

/-- Failure of the structural test has its own code. A negative
isomorphism answer always has a witness flag and two group lists. -/
def output := if h : u.ok then (u.packet h).result else []

theorem size_bound : u.input.length ≤ u.size ∧ 2^u.rank ≤ u.size := by
  have v := word_size u.data
  obtain ⟨r,s,w⟩ := parameter_bound (le_refl (score u.data.order u.t u.k))
  have l := u.valid.fits
  have m := room u.data.order u.rank
  have z := Nat.one_le_pow u.rank 2 (by decide)
  simp only [input,encode,List.length_append,Codec.nat_length,size,rank] at *
  omega

structure Known (Γ : Context α) (g : α → Attempt) : Prop where
  data : Groups.Input.Known Γ (fun i => (g i).data)
  degree : Num Γ (fun i => (g i).t)
  width : Num Γ (fun i => (g i).b)
  length : Num Γ (fun i => (g i).k)

variable {g : α → Attempt}

theorem read (w : Word Γ (fun i => (g i).input)) : Known Γ g := by
  obtain ⟨t,w⟩ := readNat w
  obtain ⟨b,w⟩ := readNat w
  obtain ⟨k,w⟩ := readNat w
  exact ⟨Groups.Input.read w,t,b,k⟩

theorem exponent : Count input rank := by
  intro α Γ f w
  have h := read (g := f) w
  exact score_num h.data.order h.degree h.length

theorem parse (w : Word Γ (fun i => (g i).expanded)) :
    Known Γ g ∧ Num Γ (fun i => Anchors.span (g i).data.r (g i).k) ∧
    Num Γ (fun i => Anchors.span (g i).data.s (g i).k) := by
  obtain ⟨p,w⟩ := readNat w
  have h := read (g := g) w
  refine ⟨h,capacity (s := fun i => (g i).rank) h.data.r h.length p ?_,
    capacity (s := fun i => (g i).rank) h.data.s h.length p ?_⟩
  · exact fun i => (Nat.le_add_left _ _).trans
      (score_mono (t := (g i).t) (k := (g i).k) (le_max_left (g i).data.r (g i).data.s))
  · exact fun i => (Nat.le_add_left _ _).trans
      (score_mono (t := (g i).t) (k := (g i).k) (le_max_right (g i).data.r (g i).data.s))

end Attempt

end GIE.Parameters
