module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixCell

@[expose] public section

/-! # Use a common address list at every depth, clearing inactive entries -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

section Cache
variable {G K I : Type} [Group G] [Group K] (A : Named G I)
    (D : Prefix.Data A K) (N : ℕ) (f : ∀ p : Pair (G × K), p.Reply)
    [DecidableEq A.Frame] [DecidableEq G]

abbrev slots := Prefix.keys A D N 0

def saved (d : ℕ) := (Prefix.build A D N d).run f

def previous : ℕ → Prefix.Cache A K
  | 0 => fun _ _ => none
  | d+1 => saved A D N f d

theorem saved_layer (d : ℕ) :
    saved A D N f d = (Prefix.layer A D N d (previous A D N f d)).run f := by
  cases d with
  | zero => rw [saved,Prefix.build]; rfl
  | succ d => rw [saved,Prefix.build,Query.run_bind]; rfl

omit [Group K] in
theorem fetch_miss (p : A.Frame × G) (l : List (A.Frame × G)) (hp : p ∉ l)
    (a : A.Frame × G → Tables.Subset.Result (G × K)) :
    Prefix.fetch A p (l.map fun j => (j,a j)) = none := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hp
    rw [List.map_cons,Prefix.fetch,ite_eq_right hp.1,ih hp.2]

theorem stored_entry (d : ℕ) (p : A.Frame × G) (hp : p ∈ slots A D N) :
    saved A D N f d p.1 p.2 =
      if A.length p.1 + d ≤ N then
        (Prefix.cell A D d (previous A D N f d) p.1 p.2).run f
      else none := by
  rcases p with ⟨x,w⟩
  simp only [slots,Prefix.keys,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,
    List.mem_map,Prod.mk.injEq] at hp
  obtain ⟨x',⟨hx,_⟩,w',hw,ex,ew⟩ := hp
  subst x' w'
  have e : (x,w) ∈ Prefix.keys A D N d ↔ A.length x + d ≤ N := by
    simp only [Prefix.keys,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map,
      Prod.mk.injEq]
    exact ⟨by rintro ⟨_,⟨_,h⟩,_,_,rfl,rfl⟩; exact h,
      fun h => ⟨x,⟨hx,h⟩,w,hw,rfl,rfl⟩⟩
  simp only [saved_layer,Prefix.layer,Query.run_bind,Query.visit_run,Prefix.save,Query.run]
  let a := fun p : A.Frame × G =>
    (Prefix.cell A D d (previous A D N f d) p.1 p.2).run f
  split
  · exact Prefix.fetch_map A _ _ (e.mpr ‹_›) a
  · exact fetch_miss A _ _ (mt e.mp ‹_›) a

end Cache

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
