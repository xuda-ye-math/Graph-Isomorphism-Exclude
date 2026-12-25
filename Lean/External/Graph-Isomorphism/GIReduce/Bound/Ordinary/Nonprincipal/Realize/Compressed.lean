module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Restore

@[expose] public section

/-!
# A logarithmic generator bound for the restored entries

Every retained generator in the pullback doubles the subgroup
order. The final transport only maps the generators by inclusion.
The bound applies even to an arbitrary reply of the local service.
-/

namespace GI.Vector.Affine.Job

open GI.FiniteAlgebra Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N}

theorem Through.pull_log {m : ℕ} {f : N.G →* Equiv.Perm (Fin m)} (t : Through x f)
    (r : t.frame.Raw) (z : GeneratorCoset N.G) (hz : t.pull r = some z) :
    z.generators.length ≤ Nat.log 2 (Nat.card N.G) := by
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp hz
  exact Nat.le_log_of_pow_le (by decide)
    ((compressWith_order (Sift.fastMember_correct _ N.faithful _ N.full) b.generators).trans
      (Subgroup.card_le_card_group _))

namespace Seed

variable (w : x.Seed) (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) (D : w.Orbit s)

theorem orbitEntry_log (r : (w.orbitFrame s O hs hn).Raw) (z : GeneratorCoset N.G)
    (hz : w.orbitEntry s O hs hn D r = some z) :
    z.generators.length ≤ Nat.log 2 (Nat.card N.G) := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [List.length_map]
  exact ((w.orbitThrough s O hs hn D).pull_log r b hb).trans
    (Nat.log_mono_right ((w.OrbitStab s O).card_le_card_group))

end Seed
end GI.Vector.Affine.Job
