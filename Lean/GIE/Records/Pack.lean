module

public import GIE.Records.Mass
public import GIE.Columns.Support

@[expose] public section

/-! # One auxiliary block numbers all labels occurring on either side -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

open Weighted
variable {u : ℕ}

abbrev Row (u : ℕ) := Weighted (Name u)

def flag (C : List Mark) (m : Mark) : Name C.length :=
  Finset.univ.filter fun j => C.get j = m

theorem flag_inj (C : List Mark) {a b : Mark} (ha : a ∈ C) (e : flag C a = flag C b) :
    a = b := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact (Finset.mem_filter.mp (show i ∈ flag C b from e ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,rfl⟩)).2

variable (C : List Mark)

def pack (s : Name u) (m : Mark) := blocks s (flag C m)

def coded (L : List (Row u)) : Support (u + C.length) :=
  let l := L.filter (fun a => decide (mass L a.tag a.key ≠ 0))
  ⟨(l.map (fun a => pack C a.key (mark L a))).dedup,List.nodup_dedup _⟩

theorem mem_code {L : List (Row u)} {w : Name (u+C.length)} :
    w ∈ (coded C L).family ↔ ∃ x m, (x,m) ∈ graph L ∧ pack C x m = w := by
  simp only [coded,Support.family,List.mem_toFinset,List.mem_dedup,List.mem_map,graph]
  constructor
  · rintro ⟨a,h,e⟩
    exact ⟨_,_,⟨a,h,rfl⟩,e⟩
  · rintro ⟨x,m,⟨a,h,eq⟩,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨a,h,e⟩

theorem mem_pack {L : List (Row u)} (h : labels L ⊆ C) (x : Name u) (m : Mark) :
    pack C x m ∈ (coded C L).family ↔ (x,m) ∈ graph L := by
  rw [mem_code]
  refine ⟨?_,fun t => ⟨_,_,t,rfl⟩⟩
  rintro ⟨a,b,t,e⟩
  obtain ⟨rfl,ef⟩ := blocks_eq.mp e
  rwa [← flag_inj C (h (marked t)) ef]

theorem apply_pack (g : Perm (Fin u)) (x : Name u) (m : Mark) :
    push (combine g 1)⁻¹ (pack C x m) = pack C (push g⁻¹ x) m := by
  rw [pack,combine_inv,inv_one,blocks_push,push_one]
  rfl

theorem move_iff {I : Type} (A B : Family I) (g : Perm I) :
    move A g = B ↔ ∀ s, s ∈ A ↔ push g⁻¹ s ∈ B := by
  constructor
  · rintro rfl s
    exact (Finset.mem_map' _).symm
  · intro h
    ext t
    rw [move,relabel,Finset.mem_map]
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact (h s).mp hs
    · intro ht
      exact ⟨push g t,(h _).mpr (by rwa [push_inv]),push_inv _ _⟩

theorem pack_equiv (L R : List (Row u)) (g : Perm (Fin u)) (h : labels L ⊆ C)
    (k : labels R ⊆ C) :
    move (coded C L).family (combine g 1) = (coded C R).family ↔ carries L R (push g⁻¹) := by
  rw [move_iff,← same_graph]
  constructor
  · intro H x m
    rw [← mem_pack C h,← mem_pack C k,← apply_pack C,H]
  · intro H s
    constructor
    · intro hs
      obtain ⟨x,m,t,rfl⟩ := (mem_code C).mp hs
      rw [apply_pack,mem_pack C k]
      exact (H _ _).mp t
    · intro hs
      obtain ⟨x,m,t,e⟩ := (mem_code C).mp hs
      have e' := apply_pack C g (push g x) m
      rw [push_inv,e] at e'
      have a := congrArg (push (combine g (1 : Perm (Fin C.length)))) e'
      rw [push_cancel,push_cancel] at a
      rw [← a,mem_pack C h, H,push_inv]
      exact t

end GIE.Records
