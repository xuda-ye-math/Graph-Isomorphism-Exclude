module

public import GIReduce.Table.Fixed.Run

@[expose] public section

/-!
# Exactness of the fixed-series algorithm

The induction is over the remaining series. The invariant is that its
bottom subgroup acts trivially on the current row set. No structural
estimate, valid-trace assumption on unused branches, or price assumption
enters this proof.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} (S : Scope R H) {r : Rates} (t : Tables.Input G) (hd : 1 ≤ d)
    (M : Merge r d) {B U : Subgroup H} (f : Replies R r t)

def Sound (next : Solver R r t B) :=
  ∀ {n : ℕ} (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker) (c : Cells H n),
    Compatible ρ (entries c) → Valid f (next ρ hb c) →
      Exact ((next ρ hb c).run f) (Matches ρ (entries c))

def Compressed (next : Solver R r t B) :=
  ∀ {n : ℕ} (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker) (c : Cells H n),
    Compact s ((next ρ hb c).run f)

theorem terminal_sound : Sound t f (terminal S r t hd) := by
  intro n ρ hb c _ hv
  have he (i : Fin n) (g : H) : ρ.act i g = i :=
    (ρ.ker_iff_fixed _).mp (hb (Subgroup.mem_top g)) i
  have hm := S.impose_exact r t hd (diagonalCells c) f hv
  dsimp only
  rw [terminal, Exact, show _ = _ from hm]
  ext g
  constructor
  · intro h i
    rw [he]
    exact h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · intro h z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    have hy := h i
    rw [he] at hy
    exact hy

namespace Factor

variable [B.Normal] [U.Normal] (A : Factor s B U) (next : Solver R r t U)

theorem visit_exact (hm : M.Correct) (ih : Sound t f next)
    (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker)
    (c : Cells H n) (hc : Compatible ρ (entries c)) (a : Fin (A.orbits ρ).count) (u : H)
    (hv : Valid f (A.visit S t hd M next ρ hb c a u)) :
    Exact ((A.visit S t hd M next ρ hb c a u).run f)
      ((A.orbits ρ).layer.table (entries c) a ((A.orbits ρ).action.act a u)) := by
  let := A.membership S
  unfold visit at hv ⊢
  split
  · rename_i h
    rw [dite_eq_left h] at hv
    exact (A.orbits ρ).abelian_exact S r t hd (A.lifts S) a c u _ f hb hc (ih _ _) hv
  · rename_i h
    rw [dite_eq_right h, valid_done] at hv
    rw [Query.run_bind, Query.run, Exact, shrink_exact]
    exact hm S t A h _ _ _ _ _ f hc hv

theorem visit_compact (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker)
    (c : Cells H n) (a : Fin (A.orbits ρ).count) (u : H) :
    Compact s ((A.visit S t hd M next ρ hb c a u).run f) := by
  let := A.membership S
  unfold visit
  split
  · exact (A.orbits ρ).abelian_compact S r t hd (A.lifts S) a c u _ f
  · rw [Query.run_bind, Query.run]
    exact shrink_compact _ _

theorem stage_sound (hm : M.Correct) (ih : Sound t f next) :
    Sound t f (fun ρ hb c => A.stage S t hd M next ρ hb c) := by
  intro n ρ hb c hc h
  let p := A.orbits ρ
  let visit := A.visit S t hd M next ρ hb c
  dsimp only at h ⊢
  rw [stage, Valid, Query.requests] at h
  have hv := (valid_bind f (p.advance S visit) (next p.action p.kernel)).mp h
  have he := p.advance_exact S visit f (entries c)
    (A.visit_exact S t hd M f next hm ih ρ hb c hc) hv.1
  have hy := ih p.action p.kernel _ (he.symm ▸ p.layer.compatible hc) hv.2
  rw [Exact, he, p.layer.solutions] at hy
  rw [stage, Query.run, Query.run_bind]
  exact hy

end Factor

namespace Chain

variable (D : Chain H s B)

theorem sound (hm : M.Correct) : Sound t f (D.run S t hd M) := by
  induction D with
  | top => exact terminal_sound _ _ _ _
  | step A tail ih => exact A.stage_sound S t hd M f _ hm ih

theorem compressed : Compressed t f (D.run S t hd M) := by
  induction D with
  | top => exact fun _ _ _ => S.impose_compact _ _ _ _ _
  | step A tail ih =>
    intro n ρ hb c
    dsimp only
    rw [run, Factor.stage, Query.run, Query.run_bind]
    exact ih _ _ _

end Chain

end GI.Tables.Fixed
