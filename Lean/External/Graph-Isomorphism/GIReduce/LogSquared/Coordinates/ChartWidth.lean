module

public import GIReduce.LogSquared.Coordinates.BinaryChart

@[expose] public section

/-!
# Trivial and defining-characteristic charts with a common width test
-/

namespace GI.LogSquared.Coordinates


namespace LinearChart
open GI.LogSquared.Models Equiv

variable {T U : Type} [Group T] [Group U] {p w l : ℕ}

def At (T : Type) [Group T] (w l p : ℕ) :=
  ∃ D : LinearChart T w, l ≤ w → CharP D.F p

theorem small [DecidableEq T] (h : Subsingleton T) (hw : w = 1) (hl : 1 < l) :
    At T w l p := by
  let s : CoverTable T := ⟨[1],fun x => List.mem_singleton.mpr (h.elim _ _),by simp⟩
  exact ⟨binary s (1 : T →* Perm (Fin 1)) (fun _ _ _ => h.elim _ _)
    ((Nat.card_fin _).trans hw.symm),fun he => (not_lt.mpr (hw ▸ he) hl).elim⟩

theorem defining (D : NaturalCover T p w) (e : T ≃* U) : At U w l p :=
  ⟨(natural D).rename e,fun _ => D.characteristic⟩

theorem transport (e : T ≃* U) (h : At T w l p) : At U w l p := by
  obtain ⟨D,hD⟩ := h
  exact ⟨D.rename e,hD⟩

theorem order (h : At T w l p) : Nat.card T ≤ 2^(w^2) := by
  obtain ⟨D,_⟩ := h
  exact D.sizes.2.trans D.sizes.1

end LinearChart
end GI.LogSquared.Coordinates

