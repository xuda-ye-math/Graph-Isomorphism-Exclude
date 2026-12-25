module

public import GITheory.LogSquared.Models.CoverTable

@[expose] public section

/-!
# Constructing subgroup tables by closure in the ambient group
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Faithful.Enumeration

variable {A B : Type}

def gather [DecidableEq B] (l : List A) (f : A → Option B)
    (h : ∀ b, ∃ a ∈ l, f a = some b) : CoverTable B where
  rows := (l.filterMap f).dedup
  all b := List.mem_dedup.mpr (List.mem_filterMap.mpr (h b))
  unique := List.nodup_dedup _

def restrictList [DecidableEq A] (l : List A) (P : A → Prop) (h : ∀ x, x ∈ l ↔ P x) :
    CoverTable {x // P x} where
  rows := (l.attach.map fun x => (⟨x.val,(h _).mp x.property⟩ : {x // P x})).dedup
  all x := List.mem_dedup.mpr (List.mem_map.mpr
    ⟨⟨x.val,(h _).mpr x.property⟩,List.mem_attach _ _,Subtype.ext rfl⟩)
  unique := List.nodup_dedup _

variable {G : Type} [Group G] [DecidableEq G] [Finite G]

def CoverTable.generate (w : CoverTable G) (s : List G) (H : Subgroup G)
    (h : listGroup s = H) : CoverTable H :=
  restrictList (words s w.rows.length) (· ∈ H) (fun x => by
    rw [complete w.length.ge,h])

def CoverTable.close (w : CoverTable G) (test : G → Bool) (P : G → Prop)
    (h : ∀ g, test g = true ↔ P g) : CoverTable (Subgroup.closure {g | P g}) :=
  w.generate (w.rows.filter test) _ (by
    unfold listGroup
    congr 1
    ext g
    exact List.mem_filter.trans ⟨fun a => (h g).mp a.2,fun a => ⟨w.all g,(h g).mpr a⟩⟩)

open scoped commutatorElement

def CoverTable.derive (w : CoverTable G) {H : Subgroup G} (s : CoverTable H) :
    CoverTable (⁅H,H⁆ : Subgroup G) :=
  w.generate (s.rows.flatMap fun x => s.rows.map fun y => ⁅x.val,y.val⁆) ⁅H,H⁆ (by
    rw [Subgroup.commutator_def]
    unfold listGroup
    congr 1
    ext g
    simp only [Set.mem_ofPred_eq,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨x,_,y,_,rfl⟩
      exact ⟨x,x.property,y,y.property,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨⟨x,hx⟩,s.all _,⟨y,hy⟩,s.all _,rfl⟩)

end GI.LogSquared.Models

