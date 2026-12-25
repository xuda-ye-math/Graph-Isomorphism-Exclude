module

public import GIReduce.Bound.Ordinary.Elementary.Available
public import GIReduce.Bound.Ordinary.Matching.Mode

@[expose] public section

/-!
# Calling the table algorithm on an available affine cover

The question bound uses the actual top order. Neither a symmetric
group on all rows nor a copy of the linear image is charged as an
auxiliary group. The original exponent for the zero-top test stays
unchanged.
-/

namespace GI.Faithful.Ordinary.Elementary.Available

open GI.Bound GI.Tables

def extent : Monomial := ⟨0,13*12⟩

def work (r : Rates) := (Table.price r).work.substitute (Matching.packet extent).asWork

def calls (r : Rates) := (Table.price r).calls.substitute (Matching.packet extent)

variable {d p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {t : Tables.Input N.G}
    {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (h : N.SmallTable (j.single hd).measure t) (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support c r extent j) (T : Tables.Reduction r d)

include h hz in
theorem measure : t.measure (N.available hg) ≤
    (Matching.packet extent).eval (Scales.mk d).P j.measure := by
  rw [Matching.packet_eval,extent,Monomial.eval,pow_zero,one_mul,pow_mul]
  exact (h.measure hz hg).trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (j.single_size hd) _) _)

include h hz ht H in
theorem limits : Table.Limits F c r (N.available hg) t := by
  have hm := measure hg hz h
  refine ⟨?_,?_,?_,fun h₀ => (ht.trans h₀.le).trans (Nat.zero_le _)⟩
  · apply le_trans _ H.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  · have hs : F.topLog ≤ F.scale := by unfold Frame.scale; omega
    exact (ht.trans hs).trans (Nat.le_mul_of_pos_right _
      (c.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos _)))
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos F.maxLog))
    apply le_trans _ H.degree
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet extent).log_substitute _ hm

def run : Query (fun u : F.Request c => u.val.Reply) (Tables.Answer N.G) :=
  Table.run T (limits hg hz h ht H)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem correct (hT : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (run hg hz h ht H T).requests f, u.val.Good (f u)) :
    t.Good (Fintype.card P) ((run hg hz h ht H T).run f) :=
  Table.correct T (limits hg hz h ht H) f hT hp hf

theorem priced (hp : T.Priced) :
    (run hg hz h ht H T).localCost f ≤ (work r).eval (Scales.mk d).F j.measure ∧
    ((run hg hz h ht H T).requests f).length ≤ (calls r).eval (Scales.mk d).P j.measure := by
  obtain ⟨h₁,h₂,_⟩ := Table.priced T (limits hg hz h ht H) f hd hp
  have hw := measure hg hz h
  rw [work,calls,Monomial.substitute_eval,Monomial.substitute_eval]
  exact ⟨h₁.trans (Monomial.mono_size _ _ (hw.trans ((Matching.packet extent).work_eval
    (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))),
    h₂.trans (Monomial.mono_size _ _ hw)⟩

end GI.Faithful.Ordinary.Elementary.Available
