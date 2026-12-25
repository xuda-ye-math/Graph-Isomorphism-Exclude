module

public import Isomorphism.LogSquared.InnerRAM.Encode

@[expose] public section

/-! # Converting arbitrary elements into the small action and back -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



variable {m : ℕ} (c : Cover (Fin m)) [IsSimpleGroup c.denote]

def pull (g : (w c).G) := Encode.value (w c) (v c) (generators c) (upstairs c) g

theorem pulled (g : (w c).G) : coord c (pull c g) = g := by
  have h : (upstairs c).map (coord c) = (generators c).map (MonoidHom.id (w c).G) :=
    (images c).trans (List.map_id _).symm
  exact Encode.substitute (w c) (v c) (generators c) (upstairs c) g
    (MonoidHom.id _) (coord c) (generated c) h

variable {α : Type} {Γ : Context α} {n : α → ℕ} {u : ∀ i, Cover (Fin (n i))}
    [∀ i, IsSimpleGroup (u i).denote] (h : Explicit.Wire.Given Γ u)

include h

theorem down_table (g : ∀ i, (u i).group)
    (hg : Scan.Table Γ (fun i => (v (u i)).act (g i))) :
    Scan.Table Γ (fun i => (w (u i)).act (coord (u i) (g i))) := by
  let a := fun i => v (u i)
  let b := fun i => w (u i)
  let s := fun i => augmented (u i)
  have hs : PermList Γ (fun i => (s i).map (a i).act) := by
    apply Word.congr ((lifts h).append (Morphism.tables _ h.relations))
    intro i
    dsimp only [s,augmented,upstairs,a]
    erw [List.map_append,List.map_map]
    rfl
  have len := Probe.count (l := fun i => (u i).relations)
    (f := fun i => (u i).group.subtype) h.relations
  have t : PermList Γ (fun i => ((s i).map (coord (u i))).map (b i).act) := by
    apply Word.congr ((chart h).2.append
      (Pairing.units b (fun i => (u i).relations) (chart h).1 len))
    intro i
    dsimp only [s,b]
    rw [paired,List.map_append,List.map_map]
    rfl
  apply Word.congr (Encode.program a b s (fun i => (s i).map (coord (u i))) g
    h.degree (chart h).1 hs t (fun _ => List.length_map _) hg)
  intro i
  exact congrArg (fun x => (Codec.permutation (b i).n).put ((b i).act x))
    (Encode.yields (a i) (b i) (s i) (g i) (coord (u i)) (spans (u i)))

theorem up_table (g : ∀ i, (w (u i)).G)
    (hg : Scan.Table Γ (fun i => (w (u i)).act (g i))) :
    Scan.Table Γ (fun i => (v (u i)).act (pull (u i) (g i))) := by
  have t : PermList Γ (fun i => (upstairs (u i)).map (v (u i)).act) := by
    apply Word.congr (lifts h)
    intro i
    dsimp only [upstairs]
    erw [List.map_map]
    rfl
  exact Encode.program (fun i => w (u i)) (fun i => v (u i)) (fun i => generators (u i))
    (fun i => upstairs (u i)) g (chart h).1 h.degree (chart h).2 t
    (fun _ => List.length_map _) hg

end GI.LogSquared.InnerRAM
end
