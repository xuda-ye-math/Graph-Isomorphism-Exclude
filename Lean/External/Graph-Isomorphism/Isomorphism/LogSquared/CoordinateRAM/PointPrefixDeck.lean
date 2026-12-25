module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixReads
public import GIMachine.Quartic.Affine.Principal.Bits
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter

@[expose] public section

/-! # Data used to evaluate a marked prefix by its frame and faithful permutation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

structure Deck where
  G : Type
  K : Type
  I : Type
  [leftGroup : Group G]
  [rightGroup : Group K]
  [eq : DecidableEq G]
  A : Named G I
  [eqFrame : DecidableEq A.Frame]
  D : Prefix.Data A K
  N : ℕ
  n : ℕ
  U : (G × K) →* Perm n
  F : ∀ p : Pair (G × K), p.Reply
  frame : A.Frame → Bits
  site : I → Bits

attribute [instance] Deck.leftGroup Deck.rightGroup Deck.eq Deck.eqFrame

namespace Deck
variable (a : Deck)

abbrev left := leftAct a.U
abbrev right := rightAct a.U
abbrev tape := slots a.A a.D a.N
abbrev image (g : a.G) := (Codec.permutation a.n).put (a.left g)
abbrev cache := Prefix.Cache a.A a.K

def mark : Option a.I → Bits
  | none => []
  | some i => true :: a.site i

structure Sound : Prop where
  unique : Function.Injective a.frame
  frames : ∀ x, x ∈ a.D.frames ↔ a.A.length x ≤ a.N
  covers : ∀ x, a.A.length x ≤ a.N → ∀ w : a.G,
    ∃ y ∈ a.D.reps x none, a.D.member x (y⁻¹ * w) = true

theorem sound {Q : Type} [Group Q] {f : a.G →* Q} {P : Prefix.Check a.A a.K}
    (h : Prefix.Correct a.A f P a.D a.N) (hf : Function.Injective a.frame) : a.Sound where
  unique := hf
  frames := h.frames
  covers x hx w := by
    obtain ⟨y,hy,v⟩ := h.cover x hx none w
    exact ⟨y,hy,(h.member x _).mpr v⟩

theorem tape_mem (x : a.A.Frame) (w : a.G) (h : (x,w) ∈ a.tape) :
    a.A.length x ≤ a.N ∧ w ∈ a.D.reps x none := by
  simp only [tape,slots,Prefix.keys,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,
    List.mem_map,Prod.mk.injEq] at h
  obtain ⟨_,⟨_,e⟩,_,t,rfl,rfl⟩ := h
  exact ⟨e,t⟩

end Deck

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
