module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Rows

@[expose] public section

/-!
# One cover over a transitive family of parents

Use the parent's generator list and the stabilizer of the selected
object for the local search. The representatives for all indices are
then obtained from the original ambient generator list.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

variable {G : Type} [Group G] [Finite G] {s : ℕ} (π : G →* Equiv.Perm (Fin s))
    (hi : Function.Injective π) (K H : Subgroup G) (k : List (K.subgroupOf H))
    (hk : listGroup k = ⊤) (p : List H) (hp : listGroup p = ⊤)
    (l : List G) (hl : listGroup l = ⊤) {R : ℕ} (hR : 1 ≤ R) (hr : R ≤ K.relIndex H)

def globalList :=
  (generators (π.comp H.subtype) (hi.comp H.subtype_injective) (K.subgroupOf H) k hk p hr).map
    H.subtype

include hp hR in
theorem global_top : listGroup (globalList π hi K H k hk p hr) = globalGroup π hi K H hr := by
  rw [globalList,listGroup_map]
  exact congrArg (Subgroup.map H.subtype)
    (generators_top (π.comp H.subtype) (hi.comp H.subtype_injective)
      (K.subgroupOf H) k hk p hr hp hR)

def make : Deck G :=
  Deck.build l hl (globalGroup π hi K H hr) (globalList π hi K H k hk p hr)
    (global_top π hi K H k hk p hp hR hr) (cap s R * H.index)
    (global_width π hi K H hr hR)

theorem inside_parent :
    (make π hi K H k hk p hp l hl hR hr).J ≤ H := global_le π hi K H hr

theorem size_bounds :
    R * H.index ≤ (make π hi K H k hk p hp l hl hR hr).size ∧
    (make π hi K H k hk p hp l hl hR hr).size ≤ cap s R * H.index := by
  rw [Deck.index]
  exact ⟨global_lower π hi K H hr,global_width π hi K H hr hR⟩

theorem size_mass (e : K ≤ H) :
    K.relIndex (make π hi K H k hk p hp l hl hR hr).J *
      (make π hi K H k hk p hp l hl hR hr).size ≤ 2^s * K.index := by
  rw [Deck.index]
  exact global_mass π hi K H hr e

def individual (K : Subgroup G) (k : List G) (hk : listGroup k = K)
    (l : List G) (hl : listGroup l = ⊤) : Deck G :=
  Deck.build l hl K k hk K.index le_rfl

theorem individual_size (K : Subgroup G) (k : List G) (hk : listGroup k = K)
    (l : List G) (hl : listGroup l = ⊤) : (individual K k hk l hl).size = K.index :=
  Deck.index _

end GI.Auxiliary.SingleExponential.Components.Covering
