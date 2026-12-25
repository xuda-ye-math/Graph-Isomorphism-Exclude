module

public import GIE.Vectors.Range
public import GIE.Machine.First

@[expose] public section

/-! # Finding the first admissible operator nonzero on the chosen submodule -/

noncomputable section
namespace GIE.Vectors

open GI GI.Vector.Affine GI.FiniteAlgebra Module
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (l : List N.V)

def candidates : List (End (ZMod p) N.V) :=
  GI.Vector.Affine.Matrix.central N.coords.endomorphisms (arrows N.coords l) N.operatorRows

theorem candidate_span (T : End (ZMod p) N.V) :
    T ∈ rowSpan (ZMod p) (candidates N l) ↔
      (∀ x, T x ∈ rowSpan (ZMod p) l) ∧ T ∈ N.action.intertwiners ⊤ := by
  have e : T ∈ rowSpan (ZMod p) N.commutingRows ↔ T ∈ N.action.intertwiners ⊤ := by
    rw [N.commutingRows_span]
    rfl
  rw [← e,candidates,Frame.commutingRows,
    GI.Vector.Affine.Matrix.central_iff,GI.Vector.Affine.Matrix.central_iff,
    arrows_iff,N.coords.endomorphisms.spans,and_iff_right Submodule.mem_top]

def live (i : Fin (candidates N l).length) :=
  ¬ ∀ j : Fin l.length, (candidates N l).get i (l.get j) = 0

structure Chosen : Prop where
  coprime : Nat.Coprime p (Nat.card N.G)
  stable : N.action.Stable (rowSpan (ZMod p) l)
  positive : rowSpan (ZMod p) l ≠ ⊥

namespace Chosen

variable {N l} (h : Chosen N l)

include h in
theorem exists_live : ∃ i, live N l i := by
  have hs : ∃ j : Fin l.length, l.get j ≠ 0 := by
    by_contra! hn
    apply h.positive
    apply bot_unique
    refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    rw [hn j]; exact Submodule.zero_mem _
  obtain ⟨j,hj⟩ := hs
  have hp : (Nat.card N.G : ZMod p) ≠ 0 := fun e =>
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp h.coprime
      ((CharP.cast_eq_zero_iff _ p _).mp e)
  obtain ⟨T,hT,hc,hn⟩ := nonzero_map N.action hp h.stable _
    (row_mem (List.get_mem l j)) hj
  by_contra n
  have le : rowSpan (ZMod p) (candidates N l) ≤
      LinearMap.ker (LinearMap.applyₗ (R := ZMod p) (M₂ := N.V) (l.get j)) := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact LinearMap.mem_ker.mpr ((not_not.mp (not_exists.mp n i : ¬live N l i)) j)
  exact hn (LinearMap.mem_ker.mp (le ((candidate_span N l T).mpr ⟨hT,hc⟩)))

def cut := (candidates N l).get (Machine.first h.exists_live)

theorem into : ∀ x, h.cut x ∈ rowSpan (ZMod p) l :=
  ((candidate_span N l _).mp (row_mem (List.get_mem _ _))).1

theorem commutes (g : N.G) (v : N.V) :
    N.action.act g (h.cut v) = h.cut (N.action.act g v) := by
  have ht : h.cut ∈ N.action.intertwiners ⊤ :=
    ((candidate_span N l _).mp (row_mem (List.get_mem _ _))).2
  exact LinearMap.congr_fun ((N.action.intertwines_iff _ _).mp ht g (Subgroup.mem_top _)) v

theorem detects : ∃ j : Fin l.length, h.cut (l.get j) ≠ 0 :=
  not_forall.mp (Machine.first_hit h.exists_live)

end Chosen
end GIE.Vectors
