module

public import Isomorphism.First.Enumeration.Mixed.Atoms.Kept

@[expose] public section

/-!
# Reading a tuple of retained even permutations

A retained letter is sent to the image in its own atom. The comparison
fixes letters in all smaller nonzero atoms. On the complement it uses
only the total sign.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

open Formula Image GI.RAM.First.Quartic.LabelScheme GI.Vector.Source.Atoms Equiv

variable {m : ℕ} (B : Fin 4 → Finset (Fin m)) (t : Product B)

def letterTarget (x : Fin m) : Fin m :=
  ((keepLetter B x).map fun y => ((t y.1).val y.2).val).getD x

theorem target_atom (c : Color) (x : Atom B c) :
    letterTarget B t x.val = (fill B t c x).val := by
  by_cases hc : 5 ≤ Fintype.card (Atom B c)
  · have hx : keepLetter B x.val = some ⟨⟨c,hc⟩,x⟩ := keepLetter_some B ⟨⟨c,hc⟩,x⟩
    rw [letterTarget,hx,fill,dite_eq_left hc]
    rfl
  have hx : keepLetter B x.val = none := by
    cases h : keepLetter B x.val with
    | none => rfl
    | some y =>
      obtain ⟨d,hd,hh⟩ := (kept B x.val).mp (by rw [h];rfl)
      have he : d = c := Subtype.ext (hd.symm.trans x.property)
      exact (hc (he ▸ hh)).elim
  rw [letterTarget,hx,fill,dite_eq_right hc]
  rfl

def readsTuple (g : Perm (Fin m)) :=
  g.sign = 1 ∧ ∀ x, x ∈ letters B → g x = letterTarget B t x

theorem tuple_iff (J : Subgroup (Perm (Fin m))) (hJ : alternatingGroup (Fin m) ≤ J)
    (g : stabilizer B J) :
    toFormal B J g = ((retainedEquiv B J hJ).symm t).val ↔ readsTuple B t g.val := by
  change toFormal B J g = (assemble B J hJ t).val ↔ _
  constructor
  · intro e
    have hi : read B J g = (fill B t,1) := congrArg Subtype.val e
    refine ⟨congrArg Prod.snd hi,fun x hx => ?_⟩
    let c : Color := ⟨pattern B x,(mem_letters B _).mp hx⟩
    let y : Atom B c := ⟨x,rfl⟩
    exact (congrArg (fun a : Ambient B => (a.1 c y).val) hi).trans (target_atom B t c y).symm
  · rintro ⟨hs,hg⟩
    apply Subtype.ext
    refine Prod.ext (funext fun c => Perm.ext fun x => Subtype.ext ?_) hs
    exact (hg x.val ((mem_letters B _).mpr (x.property.symm ▸ c.property))).trans
      (target_atom B t c x)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms
