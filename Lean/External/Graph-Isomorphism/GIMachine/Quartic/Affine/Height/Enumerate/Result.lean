module

public import GIMachine.Quartic.Affine.Height.Enumerate.Filter
public import GIMachine.Quartic.Affine.Height.Enumerate.Forward
public import GIMachine.Quartic.Affine.Height.Controls.Extend

@[expose] public section

/-!
# Enumerating retained simple projections

A successful seed test gives a simple section. Evaluate its displayed
map on the upper generators, run the extension test, then concatenate
the successful rows over the ordered scan of at most the degree squared
steps. The result uses exactly the list returned by `simpleMaps`.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

namespace Enumerate

private theorem known_of_display {α : Type} {Γ : Context α} (v : α → Atom.View)
    (s : ∀ a, List (v a).G) (y : ∀ a, MapAt (v a))
    (h : Num Γ (fun a => (target (y a)).n) ∧
      PermList Γ (fun a => (s a).map (action (y a)))) :
    Known Γ v s y := ⟨h.1,h.2⟩

set_option maxHeartbeats 800000 in
private theorem hit_display {α : Type} {Γ : Context α} (v : α → Atom.View)
    (x : ∀ a, Hit (v a)) (hn : Num Γ (fun a => (v a).n))
    (hb : Nonprincipal.Given Γ v (fun a => (x a).lower))
    (hu : Nonprincipal.Given Γ v (fun a => (x a).upper)) :
    Num Γ (fun a => (view ((x a).exposed (v a).D)).n) ∧
    PermList Γ (fun a =>
      let E := (x a).exposed (v a).D
      (x a).gens.map ((view E).act.comp
        (E.forward (x a).low ((v a).D.restrict (x a).U) (x a).kernel))) := by
  have hg := generators v (fun a => (x a).toCandidate) hu
  have hl := denominator v (fun a => (x a).toCandidate) hb
  exact forward (Γ := Γ) (fun a => (v a).restrict (x a).U)
    (fun a => (x a).gens) (fun a => (x a).generated) (T := fun a => ↥(x a).S)
    (fun a => (x a).project) (fun a => (x a).onto)
    (fun a => (x a).low) (fun a => (x a).kernel) hn hg hl

set_option maxHeartbeats 650000 in
theorem section_known {α : Type} {Γ : Context α} (v : α → Atom.View)
    (x : ∀ a, Hit (v a)) (hn : Num Γ (fun a => (v a).n))
    (hb : Nonprincipal.Given Γ v (fun a => (x a).lower))
    (hu : Nonprincipal.Given Γ v (fun a => (x a).upper)) :
    Known Γ (fun a => (v a).restrict (x a).U) (fun a => (x a).gens)
      (fun a => (x a).sectionMap (v a).D) := by
  apply known_of_display
  exact hit_display v x hn hb hu

theorem project : Project := by
  intro α Γ v s hs x hn hg hb hu
  exact Controls.extend v (fun a => (x a).U) (fun a => (x a).gens) (fun a => (x a).generated)
    (fun a => (x a).sectionMap (v a).D) hn (generators v (fun a => (x a).toCandidate) hu)
    (section_known v x hn hb hu) s hs hg

theorem enumerate (run : Project) : Enumerates := by
  intro α Γ v s hs B hn hg hb
  let m := fun a => Fintype.card (v a).X ^ 2
  have hm : Num Γ m := (hn.mul hn).congr (fun a => by simp only [m,(v a).size,pow_two])
  have hi := replay (Γ := Γ.bindFin m) (fun z => v z.1) (fun z => s z.1)
    (fun z => hs z.1) (fun z => B z.1) (hn.liftFin m) (hg.liftFin m) (hb.liftFin m)
    (Num.finIndex Γ m)
  have he := emit_rows run (Γ := Γ.bindFin m) (fun z => v z.1)
    (fun z => s z.1) (fun z => hs z.1) (hn.liftFin m) (hg.liftFin m) _ hi
  apply change_list (collect (v := v) (s := s) hm
    (fun a => indexed (v a) (s a) (hs a) (B a)) he)
  exact fun a => (scan _ _ _ _).symm

end Enumerate

theorem enumerates : Enumerates := Enumerate.enumerate Enumerate.project

end GI.RAM.First.Quartic.Inflation.Affine.Height
