module

public import Isomorphism.LogSquared.MatchRAM.Quotient

@[expose] public section

/-! # Visible data for either side of the comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

structure Deck where
  G : Type
  group : Group G
  dec : DecidableEq G
  n : ℕ
  act : G →* Perm n
  inj : Function.Injective act
  rows : List G
  all : ∀ x, x ∈ rows

attribute [instance] Deck.group Deck.dec

instance (a : Deck) : Finite a.G := Finite.of_injective _ a.inj

def Deck.mark (a : Deck) (g : a.G) := (Codec.permutation a.n).put (a.act g)
def Deck.block (a : Deck) (l : List a.G) := (Codec.permutation a.n).list.put (l.map a.act)

def Deck.ofCover (d : ModelPlay.Presentation) : Deck :=
  ⟨Central d.G,inferInstance,d.table.equal,d.n,projective d,projective_injective d,
    central d,cover d⟩

def Mark (Γ : Formula.Context α) (a : α → Deck) (x : ∀ i, (a i).G) :=
  Scan.Table Γ (fun i => (a i).act (x i))

def Items (Γ : Formula.Context α) (a : α → Deck) (l : ∀ i, List (a i).G) :=
  PermList Γ (fun i => (l i).map (a i).act)

structure Ready (Γ : Formula.Context α) (a : α → Deck) : Prop where
  size : Num Γ (fun i => (a i).n)
  rows : Items Γ a (fun i => (a i).rows)

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}

theorem ready {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}
    (w : CoordinateTable Γ u m d r) : Ready Γ (fun i => Deck.ofCover (d i)) :=
  ⟨w.rows.count,quotient_rows (d := d) w.rows.count w.permutations⟩

theorem Deck.card (d : Deck) : Nat.card d.G ≤ d.rows.length := by
  have h : Function.Surjective d.rows.get := fun x => List.mem_iff_get.mp (d.all x)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective d.rows.get h

end GI.LogSquared.Wide.Wire.MatchPlay
end
