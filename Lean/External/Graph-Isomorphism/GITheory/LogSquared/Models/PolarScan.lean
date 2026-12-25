module

public import GITheory.LogSquared.Models.PolarKernel
public import GITheory.LogSquared.Models.Selected

@[expose] public section

/-!
# A successful orthogonal tag bounds the kernel of any perfect central extension
-/

namespace GI.LogSquared.Models
open Module GI.Simple.ClassicalBridge PowerCode
variable {T F : Type} [Group T] [DecidableEq T] [Field F] [Finite F] [DecidableEq F]
    {u : List T} {hu : ∀ x, x ∈ u} {b : Parameter} {s : CoverTable F} {t : Tag F b.m}


theorem Certified.polar_four (facts : PolarFacts) (hn : 20 ≤ b.m)
    (he : Eligible b t) (hc : Certified u s b t) (M) (ht : t = .quad M) :
    SmallCentralKernel T := by
  subst t
  obtain ⟨e⟩ := Checked.equiv (show Checked u (orthogonalTable s M) from hc)
  obtain ⟨v⟩ := change_cover e (omegaCoords M).symm
  have hd : finrank F (Fin b.m → F) = b.m := by rw [finrank_pi,Fintype.card_fin]
  intro H _ _ _ q hq hz
  exact SmallCentralKernel.change
    (polar_kernel facts (by omega : 20 ≤ finrank F (Fin b.m → F))
      (show (quadratic M).polarBilin.Nondegenerate from he)) v.symm q hq hz

theorem Ready.polar_four (facts : PolarFacts) {a : Answer u.length}
    (h : Ready hu a) (M) (ht : a.2 = .quad M) : SmallCentralKernel T := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  intro H _ _ _ q hq hz
  exact Certified.polar_four facts a.1.fits.1 h.1.1 h.1.2.1 M ht q hq hz

end GI.LogSquared.Models
