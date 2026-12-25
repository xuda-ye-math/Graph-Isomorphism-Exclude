module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cycle.Round

@[expose] public section

/-!
# Bit implementation of the cyclic-or-split test

The only visible inputs are the relative-action packet, the degree
parameter and an upper bound for the request scale. The test first
reads a tag. The split branch recovers every projection in order. The
other branch recovers all lifts in the original permutation cover.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Large.Linear.Jobs
open GI.Quartic.Large.Linear.Jobs.VectorRAM

variable {α : Type} {Γ : Context α} {x : α → Transport.Query}

structure Packet (Γ : Context α) (x : α → Transport.Query) : Prop where
  large : ∀ i, 5 ≤ (x i).d
  active : ∀ i, ¬(x i).trivial
  ordered : ∀ i, (x i).N.points.Nodup
  degree : Num Γ (fun i => (x i).d)
  scale : Num Γ (fun i => (Scales.mk (x i).d).P)
  query : Word Γ (fun i => (x i).word)

namespace Packet

theorem of_bound {b : α → ℕ} (large : ∀ i, 5 ≤ (x i).d)
    (active : ∀ i, ¬(x i).trivial) (ordered : ∀ i, (x i).N.points.Nodup)
    (degree : Num Γ (fun i => (x i).d)) (bound : Num Γ b)
    (paid : ∀ i, (Scales.mk (x i).d).P ≤ b i)
    (query : Word Γ (fun i => (x i).word)) : Packet Γ x :=
  ⟨large,active,ordered,degree,
    (Cap.capped bound (Cap.square degree)).congr (fun i => min_eq_right (paid i)),query⟩

variable (h : Packet Γ x) (main : GI.CFSG)

include h main

private theorem prepared : @Core.Ready _ (Clock.short main) α Γ x := by
  let _ := Clock.short main
  exact ⟨⟨h.large,h.active,h.degree,h.scale,Transport.Data.of_word h.query⟩,h.ordered⟩

theorem run : Word Γ (fun i => Core.code (x i) (x i).A.findCore) := by
  let _ := Clock.short main
  exact Core.program (h.prepared main)

theorem tag : Num Γ (fun i => bit (Core.Divides (x i))) := by
  let _ := Clock.short main
  exact Core.Program.which Core.program (h.prepared main)

theorem cuts (r : ∀ i, (x i).A.Restriction) (hr : ∀ i, (x i).A.findCore = .inr (r i)) :
    Word Γ (fun i => Codec.nat.list.list.list.put (Core.matrices (x i) (r i))) := by
  let _ := Clock.short main
  exact Core.Program.cuts Core.program (h.prepared main) r hr

theorem lifts (s : ∀ i, Core.Result (x i)) (hs : ∀ i, (x i).A.findCore = .inl (s i)) :
    PermList Γ (fun i => Core.generators (x i) (s i)) := by
  let _ := Clock.short main
  exact Core.Program.lifts Core.program (h.prepared main) s hs

end Packet
end GI.LogSquared.CoreRAM
end
