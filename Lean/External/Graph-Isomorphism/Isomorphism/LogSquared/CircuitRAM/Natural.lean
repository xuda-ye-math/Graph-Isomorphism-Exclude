module

public import Isomorphism.LogSquared.CircuitRAM.Membership

@[expose] public section

/-! # Substitution of images in a legal word -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

variable {G H : Type} [Group G] [Group H] (f : G →* H)

theorem map_index (s : List G) (i : ℕ) :
    (s.map f).getD i 1 = f (s.getD i 1) := by
  simpa only [map_one] using List.getD_map (l := s) (n := i) (d := (1 : G)) f

theorem map_advance (s : List G) (q : Instruction) :
    (advance s q).map f = advance (s.map f) q := by
  simp only [advance,List.map_append,List.map_cons,List.map_nil,map_mul,map_inv,map_index]

theorem map_fold (s : List G) (p : List Instruction) :
    (p.foldl advance s).map f = p.foldl advance (s.map f) := by
  induction p generalizing s with
  | nil => rfl
  | cons q p ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,map_advance]

theorem map_run (s : List G) (p : List Instruction) :
    (run s p).map f = run (s.map f) p := by
  rw [run,run,map_fold,List.map_cons,map_one]

theorem replace (s : List G) (p : List Instruction) (g : G) (h : ∃ l, run s p = l ++ [g]) :
    ∃ t, run (s.map f) p = t ++ [f g] := by
  obtain ⟨l,e⟩ := h
  rw [← map_run,e,List.map_append]
  exact ⟨_,rfl⟩

theorem reflect (s : List G) (p : List Instruction) (g : G)
    (hf : Function.Injective f) (h : ∃ l, run (s.map f) p = l ++ [f g]) :
    ∃ t, run s p = t ++ [g] := by
  obtain ⟨l,e⟩ := h
  rw [← map_run,← List.reverse_inj,List.reverse_append,List.reverse_singleton,
    ← List.map_reverse,List.singleton_append] at e
  cases z : (run s p).reverse with
  | nil => simp [z] at e
  | cons x xs =>
    simp only [z,List.map_cons,List.cons.injEq] at e
    refine ⟨xs.reverse,?_⟩
    rw [← List.reverse_inj,List.reverse_append,List.reverse_singleton,List.reverse_reverse,
      List.singleton_append,z,hf e.1]

end GI.LogSquared.StraightLine
end
