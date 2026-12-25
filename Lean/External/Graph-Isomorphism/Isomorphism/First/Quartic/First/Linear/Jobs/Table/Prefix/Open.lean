module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Parse

@[expose] public section

/-!
# Opening the local wreath port of the direct branch

The middle session uses the builder's own rates. Only the price of
local work changes between the two sessions on this base. Their
allowed questions, physical payloads and reply words agree.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open SessionPort

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

theorem Scene.raw_used (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U)
    (w : x.middle.Request) (hw : x.middle.used (x.shifted h) w) :
    x.level.inner.used (x.rawTask h) w := by
  change w ∈ (x.rawTask h).requests x.level.inner.f
  rw [x.raw_requests h]
  exact hw

theorem rawRoute (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)
    (live : Live Γ z (fun i => (z i).direct (h i))) :
    Route Γ (fun i => (z i).level.inner)
      (fun i => (z i).level.inner.used ((z i).rawTask (h i))) := by
  apply SessionPort.resize (b := fun i => (z i).level)
    (A := fun i => Answer (z i).carrier)
  exact basic live

theorem middleRoute (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)
    (live : Live Γ z (fun i => (z i).direct (h i))) :
    Route Γ (fun i => (z i).middle) (fun i => (z i).middle.used ((z i).shifted (h i))) := by
  have route := rawRoute h live
  refine ⟨route.size,fun i w hw => route.good i _ ((z i).raw_used _ w hw),?_⟩
  intro β Δ e inc w seen data
  have transferred : SessionPort.Payload Δ (fun i => (z (e i)).level.inner) w :=
    ⟨data.count,data.degree,data.gens,data.left,data.right⟩
  exact route.send e inc w
    (fun i => (z (e i)).raw_used _ _ (seen i)) transferred

theorem Visible.port (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)
    (live : Live Γ z (fun i => (z i).direct (h i))) :
    Plain Γ (fun i => (z i).inner (h i)) (fun i =>
      ((z i).inner (h i)).used ((z i).localTask (h i))) :=
  SessionPort.relay (c := fun i => (z i).corridor (h i))
    (fun i => (z i).localTask (h i)) (middleRoute h live)
    (v.parsed h).points (v.parsed h).auxiliary

end GI.Quartic.TableRAM.Primitive

