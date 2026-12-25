module

public import GIE.Routes.Redirect

@[expose] public section

/-! # Each obstructed terminal has a distinct unobstructed predecessor witness -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

namespace Optimal

theorem direct (s : Optimal U M a f) (w : Bags G U M)
    (l : Bypass U M a f j i p) (e : i ≠ j) :
    clean f i ∧ Line.prior M (f i) (f j).dest := by
  let g := Function.update f i p
  have t : Family U M a g := s.single l.good (fun r u => ⟨(l.fresh r).symm,l.clear r u⟩)
  have b := update_cost i p M f
  change price M g + _ = _ at b
  have d := l.shorter e
  have c := s.least _ t
  have k := s.retain t (by omega)
  refine ⟨?_,l.origin e (by omega)⟩
  have h : unused g (f i).dest := by
    intro r
    by_cases z : r = i
    · subst r; simpa only [g,Function.update_self] using (l.fresh i).symm
    · simpa only [g,Function.update_of_ne z] using (s.sep z).1
  intro r u
  by_contra n
  apply k.avoid w (s.path i).bag h r
  simpa only [g,Function.update_of_ne n] using u

theorem indirect (s : Optimal U M a f) (w : Bags G U M)
    (l : Bypass U M a f j j p) (e : i ≠ j) (v : (f i).visit (f j).dest) :
    clean f i ∧ Line.prior M (f i) (f j).dest := by
  obtain ⟨x,d,memD⟩ := v
  obtain ⟨q,m,b,_,h⟩ := (s.path i).truncate w (s.path j).bag d memD
  let g := Function.update (Function.update f i q) j p
  have t : Family U M a g := s.two e m l.good
    ⟨by rw [b]; exact l.fresh j,fun z c u => l.clear i e z u (h.sub c)⟩
    (fun r a y => ⟨⟨by rw [b]; exact (s.sep y.symm).1,fun z c => (s.sep a.symm).2 z (h.sub c)⟩,
      ⟨(l.fresh r).symm,l.clear r y⟩⟩)
  have a₁ := update_cost i q M f
  have a₂ := update_cost j p M (Function.update f i q)
  rw [Function.update_of_ne e.symm] at a₂
  change price M g + _ = _ at a₂
  have h₁ := l.price
  have neq : (f i).dest ≠ q.dest := by rw [b]; exact (s.sep e).1
  have h₂ := h.strict neq
  have c := s.least _ t
  have k := s.retain t (by omega)
  refine ⟨?_,b ▸ h.origin neq (by omega)⟩
  have u : unused g (f i).dest := by
    intro r
    by_cases z : r = j
    · subst r; simpa only [g,Function.update_self] using (l.fresh i).symm
    unfold g
    rw [Function.update_of_ne z]
    by_cases y : r = i
    · subst r; rw [Function.update_self]; exact neq.symm
    rw [Function.update_of_ne y]
    exact (s.sep y).1
  intro r t
  by_contra n
  by_cases z : r = j
  · subst r
    exact s.exchange w e ⟨x,d,memD⟩ t
  apply k.avoid w (s.path i).bag u r
  simpa only [g,Function.update_of_ne n,Function.update_of_ne z] using t

theorem associate [DecidableEq V] {k : ℕ} (s : Optimal U M a f) (w : Thick G U k M)
    (n : Fintype.card I = k) (j : I) (z : ¬ clean f j) :
    ∃ i, clean f i ∧ Line.prior M (f i) (f j).dest := by
  obtain ⟨B,b,u,d⟩ := unused_neighbor s.toFamily w n j
  obtain ⟨i,p,l⟩ := s.bypass w.toBags b u d
  by_cases v : i = j
  · subst i
    unfold clean at z
    push Not at z
    obtain ⟨i,a,t⟩ := z
    exact ⟨i,s.indirect w.toBags l t a⟩
  exact ⟨i,s.direct w.toBags l v⟩

end Optimal

end GIE.Routes
