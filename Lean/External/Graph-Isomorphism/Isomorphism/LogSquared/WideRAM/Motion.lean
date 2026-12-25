module

public import Isomorphism.LogSquared.WideRAM.Accept

@[expose] public section

/-!
# Access to both possible auxiliary actions

An induced list can be requested in an extended context, for instance
inside a loop over generators. The only extra input is the original
packet, still readable there.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

abbrev Motion (x : Job) (c : Rules) (w p : ℕ) := Origin.Action x.F c w p

structure Access (Γ : Context α) (y : α → Job) (a : ∀ i, (y i).Motion c w p) : Prop where
  size : Num Γ (fun i => (a i).degree)
  image : ∀ {β : Type} {Δ : Context β} (g : β → α)
    (s : ∀ i, List (y (g i)).j.cover.group),
    Word Δ (fun i => (y (g i)).j.payload.encode) →
    PermList Δ (fun i => (s i).map (y (g i)).j.cover.group.subtype) →
    PermList Δ (fun i => (s i).map (a (g i)).perm)

theorem empty_access (c : Rules) (w p : ℕ)
    (h : ∀ i, Origin.pureTest (y i).F = true) :
    Access Γ y (fun i => Origin.empty (y i).F c w p
      ((Origin.pure_iff _).mp (h i))) := by
  refine ⟨Num.const Γ 0,?_⟩
  intro β Δ g s _ hs
  have hl : Num Δ (fun i => (s i).length) :=
    hs.count.congr (fun _ => List.length_map _)
  apply PermList.build (hl.congr (fun _ => (List.length_map _).symm))
  apply (Restrict.flatMap_word (l := s) (f := fun _ _ => (Codec.permutation 0).put 1)
    hl (Scan.Table.identity (Num.const _ 0))).congr
  intro i
  rw [List.flatMap_map]
  rfl

theorem orbit_access (c : Rules) (w p : ℕ) (hy : Reads Γ y)
    (h : ∀ i, (y i).accepts c) :
    Access Γ y (fun i => Origin.orbit (y i).F c w p (y i).hd
      (h i).2 (h i).1) := by
  obtain ⟨hn,_,hr⟩ := cover_data (j := fun i => (y i).j) hy.packet
  refine ⟨(orbit_data (j := fun i => (y i).j) hn hr).1,?_⟩
  intro β Δ g s hw hs
  obtain ⟨hn,_,hr⟩ := cover_data (j := fun i => (y (g i)).j) hw
  obtain ⟨hm,hp⟩ := orbit_data (j := fun i => (y (g i)).j) hn hr
  exact orbit_list (j := fun i => (y (g i)).j) s hn hs hm hp

end Job

end GI.LogSquared.Wide.Wire
end
