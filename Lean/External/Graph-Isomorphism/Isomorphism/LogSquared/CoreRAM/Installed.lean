module

public import Isomorphism.LogSquared.CoreRAM.Cost

@[expose] public section

/-!
# One block for the decisions used by the installed search

The program is chosen even before fixing the outer extent exponent.
It reads the degree followed by the relative-action word. The branch
bit distinguishes a completed zero answer from a search decision.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM
open GI.RAM GI.RAM.First
open GI.Quartic.Large.Linear.Jobs
open GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Faithful GI.Faithful.Ordinary
open GI.Vector.Homogeneous GI.LogSquared.Wide
open scoped _root_.Classical

abbrev Valid := {q : Transport.Query // 5 ≤ q.d ∧ (¬q.trivial → q.N.points.Nodup)}

theorem uniform (main : GI.CFSG) :
    ∃ (P : ℕ → Program) (rate : ℕ → ℕ),
    ∀ {d e : ℕ} (j : Internal d) (q : Transport.Query), 5 ≤ d → q.d = d →
      (¬q.trivial → q.N.points.Nodup) → Transport.Fits q ((VectorEntry.size j e)^12) →
      ∀ k (s : State), high k s → s.reg 2 = [] → s.reg 3 = [] → s.reg 4 = [] →
        RunsTo (P k) (s.set 0 (header d q.word)) (s.set 0 (route q))
          (Track.Cost.workFee j (rate e)) := by
  obtain ⟨P,a,b,h⟩ := dispatch main (fun z : Valid => z.val) (fun z => z.property.1)
    (fun z => z.property.2)
  choose rate price using fun e => pay e a b
  refine ⟨P,rate,?_⟩
  intro d e j q hd he ho hq k s hs h₂ h₃ h₄
  let z : Valid := ⟨q,he.symm ▸ hd,ho⟩
  have hu := h k z s hs h₂ h₃ h₄
  dsimp only [z] at hu
  rw [he] at hu
  exact hu.mono (price e j q hq)

theorem installed (main : GI.CFSG) :
    ∃ (P : ℕ → Program) (rate : ℕ → ℕ),
    ∀ {d e p u w v fee cost : ℕ} {j : Internal d} {R : Frame j}
      [Fact p.Prime] {Ω : Type} [Fintype Ω] [DecidableEq Ω]
      {N : GI.Vector.Affine.Frame.{0,0} p Ω d}
      (D : Wide.CoreSearch.Installed R e fee cost) (A : Relative N u w v)
      (hn : N.Bounds (VectorEntry.size j e)) (hr : A.roots.length ≤ (VectorEntry.size j e)^12)
      (path : Track.Reaches R e A.profile) (y : N.VectorPair),
      5 ≤ d → N.points.Nodup →
      ∀ k (s : State), high k s → s.reg 2 = [] → s.reg 3 = [] → s.reg 4 = [] →
        let q := query j A y.source y.target
        RunsTo (P k) (s.set 0 (header d q.word))
          (s.set 0 (false :: Core.code q (D.run N A hn hr path).test))
          (Track.Cost.workFee j (rate e)) := by
  obtain ⟨P,rate,h⟩ := uniform main
  refine ⟨P,rate,?_⟩
  intro d e p u w v fee cost j R hp Ω hf he N D A hn hr path y hd ho k s hs h₂ h₃ h₄
  let q := query j A y.source y.target
  have active : ¬q.trivial := fun h => h.elim y.left y.right
  have H := h j q hd rfl (fun _ => ho) (fits main A hn hr path y.source y.target)
    k s hs h₂ h₃ h₄
  rw [route,ite_eq_right active] at H
  dsimp only
  rw [(D.exact N A hn hr path).1]
  exact H

end GI.LogSquared.CoreRAM
end
