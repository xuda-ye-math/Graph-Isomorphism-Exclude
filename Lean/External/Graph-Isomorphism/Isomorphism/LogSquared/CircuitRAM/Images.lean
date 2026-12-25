module

public import Isomorphism.LogSquared.CircuitRAM.Evaluation

@[expose] public section

/-! # The value of a word after replacing the input permutations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
namespace Evaluate


variable {G K : Type} [Group G] [Group K]

def output (s : List G) (p : List Instruction) := (run s p).getLastD 1

theorem last (s : List G) (p : List Instruction) :
    ∃ t, run s p = t ++ [output s p] := by
  have h : run s p ≠ [] := by
    intro e
    have u := total (1 :: s) p
    rw [← run,e,List.length_nil,List.length_cons] at u
    omega
  refine ⟨(run s p).dropLast,?_⟩
  unfold output
  have e := congrArg (fun r : List G => r.getLastD 1) (List.dropLast_concat_getLast h)
  simp only [List.getLastD_concat] at e
  rw [← e,List.dropLast_concat_getLast]

theorem output_map (s : List G) (p : List Instruction) (f : G →* K) :
    output (s.map f) p = f (output s p) := by
  obtain ⟨t,e⟩ := replace f s p (output s p) (last s p)
  rw [output,e,List.getLastD_concat]

theorem image_word {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    {p : α → List Instruction}
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (legal : ∀ a, LegalProgram (s a).length (p a))
    (hp : Word Γ (fun a => formatGate.list.put (p a))) :
    Scan.Table Γ (fun a => (v a).act (output (s a) (p a))) := by
  let enc := fun a => Quartic.Inflation.Solvable.Multiplicative.source (v a)
  have D := Quartic.Inflation.Solvable.Multiplicative.source_data v hn
  have inverse : Inversion Γ (fun a => (v a).G) enc := by
    intro β Δ e inc x hx
    apply Word.congr (Scan.Table.inv (p := fun b => (v (e b)).act (x b)) hx (hn.weaken inc))
    intro b
    simp only [enc,Quartic.Inflation.Solvable.Multiplicative.source,map_inv]
  have k := Probe.count (l := s) (f := fun a => (v a).act) hs
  have w : Word Γ (store enc s) := by
    apply Word.congr (Fields.tabulate (f := fun a i => enc a ((s a).get i)) k
      (Probe.entries (l := s) (f := fun a => (v a).act) hs hn))
    intro a
    exact congrArg GI.RAM.Quartic.Aligned.Common.fields
      (List.ofFn_getElem_eq_map (s a) (enc a))
  exact result D inverse legal hp k w (fun a => output (s a) (p a)) (fun a => last _ _)

end Evaluate

end GI.LogSquared.StraightLine
end
