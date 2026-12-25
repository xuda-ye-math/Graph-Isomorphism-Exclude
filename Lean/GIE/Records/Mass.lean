module

public import GIE.Records.Join
public import GIE.Machine.Weights

@[expose] public section

/-! # The graph of the positive multiplicity function -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

structure Weighted (X : Type) where
  key : X
  tag : Bits
  weight : ℕ

namespace Weighted

variable {X Y Z : Type} {L : List (Weighted X)} {c : Bits} {x : X} {n : ℕ}

def map (f : X → Y) (a : Weighted X) : Weighted Y := ⟨f a.key,a.tag,a.weight⟩

def word (f : X → Bits) (a : Weighted X) :=
  pair (f a.key) (pair a.tag (Binary.code a.weight))

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def contribution (c : Bits) (x : X) (a : Weighted X) :=
  if a.tag = c ∧ a.key = x then a.weight else 0

def mass (L : List (Weighted X)) (c : Bits) (x : X) :=
  (L.map (contribution c x)).sum

def carries (L : List (Weighted X)) (M : List (Weighted Y)) (f : X → Y) :=
  ∀ c x, mass L c x = mass M c (f x)

theorem map_mass (L : List (Weighted X)) {f : X → Y} (hf : Function.Injective f)
    (c : Bits) (x : X) :
    mass (L.map (map f)) c (f x) = mass L c x := by
  simp [mass,contribution,map,List.map_map,hf.eq_iff,Function.comp_def]
  rfl

theorem map_carries (L : List (Weighted X)) (M : List (Weighted Y))
    {f : X → Z} {g : Y → Z} (hf : Function.Injective f)
    (hg : Function.Injective g) (a : X ≃ Y) (b : Z ≃ Z)
    (e : ∀ x, b (f x) = g (a x)) :
    carries (L.map (map f)) (M.map (map g)) b ↔ carries L M a := by
  constructor
  · intro h c x
    simpa only [e,map_mass L hf,map_mass M hg] using h c (f x)
  · intro h c z
    by_cases p : ∃ x, f x = z
    · obtain ⟨x,rfl⟩ := p
      rw [e,map_mass L hf,map_mass M hg,h]
    have q : ¬ ∃ y, g y = b z := by
      rintro ⟨y,hy⟩
      exact p ⟨a.symm y,b.injective (by rw [e,Equiv.apply_symm_apply,hy])⟩
    suffices h₀ : ∀ {T : Type} (R : List (Weighted T)) (k : T → Z) (w : Z),
        (¬ ∃ i, k i = w) → mass (R.map (map k)) c w = 0 by
      rw [h₀ L f z p,h₀ M g _ q]
    intro T R k w hw
    push Not at hw
    simp [mass,contribution,map,List.map_map,Function.comp_def,hw]

abbrev Mark := Bits × ℕ
def mark (L : List (Weighted X)) (a : Weighted X) : Mark := (a.tag,mass L a.tag a.key)
def labels (L : List (Weighted X)) := L.map (mark L)

def graph (L : List (Weighted X)) : Finset (X × Mark) :=
  ((L.filter (fun a => decide (mass L a.tag a.key ≠ 0))).map (fun a => (a.key,mark L a))).toFinset

theorem witness (h : mass L c x ≠ 0) : ∃ a ∈ L, a.tag = c ∧ a.key = x ∧ a.weight ≠ 0 := by
  by_contra! hn
  apply h
  unfold mass
  have hz : L.map (contribution c x) = L.map (fun _ => 0) := by
    apply List.map_congr_left
    intro a ha
    unfold contribution
    split
    · rename_i h
      exact hn a ha h.1 h.2
    · rfl
  rw [hz]
  simp

theorem graph_iff : (x,c,n) ∈ graph L ↔ mass L c x = n ∧ n ≠ 0 := by
  simp only [graph,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,mark,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a,⟨_,ha⟩,rfl,rfl,rfl⟩
    exact ⟨rfl,ha⟩
  · rintro ⟨rfl,h⟩
    obtain ⟨a,ha,rfl,rfl,_⟩ := witness h
    exact ⟨a,⟨ha,h⟩,rfl,rfl,rfl⟩

theorem marked {m : Mark} (h : (x,m) ∈ graph L) : m ∈ labels L := by
  obtain ⟨a,ha,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact List.mem_map.mpr ⟨a,(List.mem_filter.mp ha).1,congrArg Prod.snd e⟩

theorem same_graph (L : List (Weighted X)) (M : List (Weighted Y)) (f : X → Y) :
    (∀ x m, (x,m) ∈ graph L ↔ (f x,m) ∈ graph M) ↔ carries L M f := by
  constructor
  · intro h c x
    by_cases a : mass L c x = 0
    · rw [a]
      by_contra hb
      exact (graph_iff.mp ((h x _).mpr (graph_iff.mpr ⟨rfl,Ne.symm hb⟩))).2
        ((graph_iff.mp ((h x _).mpr (graph_iff.mpr ⟨rfl,Ne.symm hb⟩))).1.symm.trans a)
    · exact (graph_iff.mp ((h x _).mp (graph_iff.mpr ⟨rfl,a⟩))).1.symm
  · rintro h x ⟨c,n⟩
    rw [graph_iff,graph_iff,h c x]

end Weighted

end GIE.Records
