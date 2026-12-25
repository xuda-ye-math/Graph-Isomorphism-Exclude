module

public import Isomorphism.LogSquared.CoordinateRAM.AtlasPull

@[expose] public section

/-! # Three observations suffice for the restricted pullback -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

/-- The two permutation actions can have different degrees. Only their
values on the ordered source generators and the projected answer are read. -/
structure AtlasPort where
  G : Type
  H : Type
  [source : Group G]
  [target : Group H]
  m : ℕ
  n : ℕ
  u : G →* Perm m
  v : H →* Perm n
  hu : Function.Injective u
  hv : Function.Injective v
  f : G →* H
  s : List G
  b : Option (GeneratorCoset H)

namespace AtlasPort
attribute [instance] source target

variable (a : AtlasPort)

def start := a.s.map a.u
def across := (a.s.map a.f).map a.v
def projected := Solvable.reply a.v a.b
def output := Solvable.reply a.u
  ((Lifts.compute a.u a.v a.hu a.hv a.f a.s).pullAnswer 1 a.b)

theorem read (x : α → AtlasPort) (hm : Num Γ (fun i => (x i).m))
    (hn : Num Γ (fun i => (x i).n)) (hs : PermList Γ (fun i => (x i).start))
    (ht : PermList Γ (fun i => (x i).across))
    (hb : Word Γ (fun i => (x i).projected)) :
    Word Γ (fun i => (x i).output) := by
  apply pullChart (fun i => (x i).u) (fun i => (x i).v)
    (fun i => (x i).hu) (fun i => (x i).hv) (fun i => (x i).f)
    (fun i => (x i).s) (fun i => (x i).b) hm hn hs _ hb
  apply Word.congr ht
  intro i
  dsimp only [across]
  rw [List.map_map]
  rfl

end AtlasPort

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
