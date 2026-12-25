module

public import GITheory.LogSquared.Models.Recovered

@[expose] public section

/-!
# Uniform estimates even if the first successful tag differs from the original one
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable [DecidableEq T] {u : List T} [DecidableEq F] [Finite F]
    {s : CoverTable F} {b : Parameter} {t : Tag F b.m}

theorem Checked.equiv {G : Type} [Group G] [DecidableEq G] {w : CoverTable G}
    (h : Checked u w) : Nonempty (Central G ≃* T) := by
  obtain ⟨_,_,he,_⟩ := h
  exact he

theorem Certified.sizes [Finite T] [Nontrivial T] (hb : Fits u.length b)
    (hf : Nat.card F = b.p^b.a) (ht : Eligible b t) (h : Certified u s b t) :
    Sizes T F b.m := by
  have hm := hb.1
  cases t with
  | sl =>
    obtain ⟨e⟩ := Checked.equiv (show Checked u (special s b.m) from h)
    obtain ⟨p,_,hk⟩ := quotient e
    exact from_linear hm (by omega) p hk.le
  | sp =>
    obtain ⟨e⟩ := Checked.equiv (show Checked u (spTable s (b.m/2)) from h)
    change b.m = 2*(b.m/2) at ht
    rw [ht]
    exact recovered_sp (by omega) e
  | su =>
    obtain ⟨e⟩ := Checked.equiv
      (show Checked u (suTable s b.m (b.p^(b.a/2))) from h)
    change b.a = (b.a/2)*2 at ht
    have ha := hb.2.2.1
    exact recovered_su hm hb.2.1 (by omega) (by rw [← pow_mul,← ht,hf]) e
  | quad A =>
    obtain ⟨e⟩ := Checked.equiv (show Checked u (orthogonalTable s A) from h)
    exact recovered_omega hm A ht e

theorem accepted [Finite T] [Nontrivial T] (hu : ∀ x, x ∈ u)
    (hb : b ∈ parameters u.length) (hf : Nat.card F = b.p^b.a)
    (he : selectTag u s b = some t) :
    Eligible b t ∧ Certified u s b t ∧ Sizes T F b.m := by
  obtain ⟨ht,hc⟩ := select_sound hu s he
  exact ⟨ht,hc,hc.sizes ((mem_parameters _ _).mp hb) hf ht⟩

end GI.LogSquared.Models

