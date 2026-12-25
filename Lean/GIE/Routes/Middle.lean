module

public import GIE.Routes.Tubes

@[expose] public section

/-! # Private intermediate bags for pairs of arms -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

variable [DecidableEq V] {h k : ℕ}

structure Middle (M : Finset (Finset V)) (f : I → Line G)
    (r : Port h ↪ I) (b : Pair h ↪ Finset V) : Prop where
  mem : ∀ e, b e ∈ M
  free : ∀ e, unused f (b e)
  left : ∀ e, (quotient G).Adj (f (r e.val)).dest (b e)
  right : ∀ e, (quotient G).Adj (f (r (flipPort e))).dest (b e)

theorem middle (s : Family U M a f) (w : Thick G U k M) (n : Fintype.card I = k)
    (r : Port h ↪ I) : ∃ b, Middle M f r b := by
  let O := univ.image fun i => (f i).dest
  let N (i) := nbr (quotient G) M (f i).dest
  let S (e : Pair h) := (N (r e.val) ∩ N (r (flipPort e))) \ O
  have count (e : Pair h) : Fintype.card (Pair h) ≤ (S e).card := by
    have l : Fintype.card (Pair h) ≤ k := by
      rw [← n]
      exact Fintype.card_le_of_injective (fun p : Pair h => r p.val)
        (r.injective.comp Subtype.val_injective)
    have v : O.card ≤ k := card_image_le.trans (card_univ.trans n).le
    have z : 2*k ≤ (N (r e.val) ∩ N (r (flipPort e))).card :=
      w.rich _ (s.path _).bag _ (s.path _).bag
    have u : (N (r e.val) ∩ N (r (flipPort e))).card ≤ (S e).card + O.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨b,hb⟩ := assign S count
  have both (e) := mem_inter.mp (mem_sdiff.mp (hb e)).1
  exact ⟨b,fun e => (mem_nbr.mp (both e).1).1,
    fun e i h => (mem_sdiff.mp (hb e)).2 (mem_image.mpr ⟨i,mem_univ _,h⟩),
    fun e => (mem_nbr.mp (both e).1).2,fun e => (mem_nbr.mp (both e).2).2⟩

variable {r : Port h ↪ I} {b : Pair h ↪ Finset V}

def channel (f : I → Line G) (r : Port h ↪ I) (b : Pair h ↪ Finset V)
    (e : Pair h) := tube (f (r e.val)) ∪ tube (f (r (flipPort e))) ∪ b e

theorem Middle.apart (d : Middle M f r b) (s : Optimal U M a f) (w : Bags G U M)
    (c : ∀ i, clean f (r i)) {e g : Pair h} (u : e ≠ g) :
    Disjoint (channel f r b e) (channel f r b g) := by
  unfold channel
  have distinct {i j : Port h} (m : i ≠ j) :=
    s.apart w (c i) (c j) (r.injective.ne m)
  have t (i e) := s.empty w (d.mem e) (d.free e) i
  simp only [disjoint_union_left]
  simp only [disjoint_union_right]
  exact ⟨⟨⟨⟨distinct (Subtype.val_injective.ne u),distinct (no_reverse _ _)⟩,t _ _⟩,
    ⟨⟨distinct (no_reverse _ _).symm,distinct (fun v => u (flip_inj v))⟩,t _ _⟩⟩,
    ⟨⟨(t _ _).symm,(t _ _).symm⟩,w.apart _ (d.mem e) _ (d.mem g) (b.injective.ne u)⟩⟩

end GIE.Routes
