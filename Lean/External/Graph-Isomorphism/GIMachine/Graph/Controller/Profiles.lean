module

public import GIMachine.Graph.Controller.Vector
public import GIMachine.Graph.Controller.Components

@[expose] public section

/-!
# Measuring all candidate anchors

The two arrays contain one unary field per original vertex. Their
values are intrinsic to the components. The computation never asks
for a generator list.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len deg : ℕ} {r t : Rows n} {s : State}

def profile (table orderDst scoreDst : ℕ) : Program :=
  .seq (vector 22 orderDst (runOrder table)) (vector 23 scoreDst (runPeak table))

def profileFee (n len : ℕ) :=
  1 + vectorFee n n (orderFee n len) + vectorFee n (limit n) (peakFee n len)

def withProfile (s : State) (orderDst scoreDst : ℕ) (r : Rows n) : State :=
  (s.set orderDst ((Codec.nat.vector n).put (componentSize r))).set scoreDst
    ((Codec.nat.vector n).put (score r))

theorem profile_run (h : Area s table r len) {i j : ℕ} (hi : 24 ≤ i) (hj : 24 ≤ j)
    (hne : i ≠ j) (h₉ : s.reg 9 = []) (ha : s.reg i = []) (hb : s.reg j = []) :
    RunsTo (profile table i j) s (withProfile s i j r) (profileFee n len) := by
  have l := vector_run h hi (.inl (rfl : 22 = 22)) h₉ (componentSize r)
    (p := runOrder table) (fee := orderFee n len)
    (fun _ hu a => hu.order_run a) (componentSize_bound r)
  rw [ha,List.append_nil] at l
  have next := h.set (i := i) (by omega) ((Codec.nat.vector n).put (componentSize r))
  have m := vector_run next hj (.inr (rfl : 23 = 23)) (by simp [show 9 ≠ i by omega,h₉])
    (score r) (p := runPeak table) (fee := peakFee n len)
    (fun _ hu a => hu.score_run a) (score_bound r)
  rw [State.set_other _ hne.symm,hb,List.append_nil] at m
  exact l.seq m

def profiles : Program := .seq (profile 14 24 25) (profile 15 26 27)

def profiled (deg : ℕ) (r t : Rows n) : State :=
  withProfile (withProfile (tables deg r t) 24 25 r) 26 27 t

theorem tables_empty (hd : 28 ≤ deg) {j : ℕ}
    (hj : j = 3 ∨ j = 9 ∨ 17 ≤ j ∧ j < 20 ∨ 22 ≤ j ∧ j < 28) :
    (tables deg r t).reg j = [] := by
  simp [tables,loaded,State.initial,show j ≠ 21 by omega,show j ≠ 20 by omega,
    show j ≠ 15 by omega,show j ≠ 14 by omega,show j ≠ 7 by omega,show j ≠ deg by omega]

theorem tables_area {u : Rows n} (hd : 28 ≤ deg)
    (h : RowsAt (loaded deg r t) table u len) :
    Area (tables deg r t) table u len :=
  ⟨(h.set (i := 20) (by omega) _).set (i := 21) (by omega) _,
    tables_empty hd (by decide),tables_empty hd (by decide),tables_empty hd (by decide),
    tables_empty hd (by decide),tables_empty hd (by decide),tables_empty hd (by decide)⟩

theorem profile_bound (n : ℕ) : 1 + profileFee n (extent n) + profileFee n (extent n)
    ≤ 2048*(n+2)^8 := by
  unfold profileFee vectorFee fieldBodyFee limit peakFee peakLoopFee peakStepFee recordFee
    measureFee countFlagsFee countInFee crossesFee orderFee componentFee searchFee roundsFee
    countOldFee expandFee initFee tableFee testFee predecessorFee adjacencyCost containsCost
    allCost fieldFee extent
  ring_nf
  omega

theorem profiles_run {G H : SimpleGraph (Fin n)}
    (hd : 28 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RunsTo profiles (tables deg r t) (profiled deg r t) (2048*(n+2)^8) := by
  have h := tables_area hd (loaded_left (by omega) hr ht)
  have first := profile_run h (i := 24) (j := 25) (by decide) (by decide) (by decide)
    (tables_empty hd (by decide)) (tables_empty hd (by decide)) (tables_empty hd (by decide))
  let u := withProfile (tables deg r t) 24 25 r
  have v := tables_area hd (loaded_right (by omega) hr ht)
  have ready : Area u 15 t (extent n) :=
    (v.set (i := 24) (by omega) _).set (i := 25) (by omega) _
  have second := profile_run ready (i := 26) (j := 27) (by decide) (by decide) (by decide)
    (by simp [u,withProfile,tables_empty (j := 9) hd (by decide)])
    (by simp [u,withProfile,tables_empty (j := 26) hd (by decide)])
    (by simp [u,withProfile,tables_empty (j := 27) hd (by decide)])
  exact (first.seq second).mono (profile_bound n)

end GI.RAM.GraphControl
