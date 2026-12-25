module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixInstall

@[expose] public section

/-! # Decode the two counted halves and recover the frame length -/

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

open GI.LogSquared.Models
namespace Roster
variable {X Y : α → Type} {v : ∀ i, CoverTable (X i)} {f : ∀ i, CoverTable (Y i)}
    {x : ∀ i, List (X i) × List (Y i)}

theorem count {s : α → List ℕ} (h : Word Γ (fun i => Codec.nat.list.put (s i))) :
    Num Γ (fun i => (s i).length) :=
  h.headField.congr (fun _ => field_zero _ _)

theorem halves (h : Word Γ (fun i => stamp (v i) (f i) (x i))) :
    Word Γ (fun i => Codec.nat.list.put ((x i).1.map (rank (v i)))) ∧
    Word Γ (fun i => Codec.nat.list.put ((x i).2.map (rank (f i)))) := by
  let s := fun i => (x i).1.map (rank (v i))
  let t := fun i => (x i).2.map (rank (f i))
  have e : Word Γ (fun i => Codec.nat.list.put (s i) ++ Codec.nat.list.put (t i)) := h
  have u : Num Γ (fun i => (s i).length) := by
    apply e.headField.congr
    intro i
    change field ((Codec.nat.put (s i).length ++ _) ++ _) 0 = _
    rw [List.append_assoc,field_zero]
  have y : Word Γ (fun i => Codec.nat.list.put (t i)) := by
    apply (e.afterFields (u.add (Num.const Γ 1))).congr
    intro i
    change afterFields ((Codec.nat.put (s i).length ++ (s i).flatMap Codec.nat.put) ++ _) _ = _
    rw [List.append_assoc,Restrict.after_succ]
    exact Restrict.after_unary (s i) (Codec.nat.list.put (t i)) 0
  exact ⟨(Restrict.before_word e y).congr fun _ => Restrict.before_append _ _,y⟩

theorem height (h : Word Γ (fun i => stamp (v i) (f i) (x i))) :
    Num Γ (fun i => (x i).1.length + (x i).2.length) := by
  obtain ⟨l,r⟩ := halves h
  exact ((count l).add (count r)).congr fun _ => by simp only [List.length_map]

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
