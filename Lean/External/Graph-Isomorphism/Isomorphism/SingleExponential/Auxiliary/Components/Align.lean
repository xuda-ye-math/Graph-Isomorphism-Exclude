module

public import Isomorphism.SingleExponential.Auxiliary.Components.Reify
public import GIMachine.First.Align.OnList
public import GIMachine.First.Align.Transport
public import GIMachine.First.Direct.Extension.Columns

@[expose] public section

/-!
# Aligning a source row with the requested destination

The two actions are paired on the ordered generators before the
Schreier scan. Projection of its first successful occurrence gives
exactly the chosen representative and the ordered stabilizer list.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]

namespace Presented

variable (h : Presented Γ q) (o : ∀ i, (q i).Orbit)
    (n : Num Γ (fun i => (o i).count))
    (act : PermList Γ (fun i => (q i).gens.map (o i).action.toPerm))
    (j k : ∀ i, (o i).Index) (hj : Num Γ (fun i => (j i).val))
    (hk : Num Γ (fun i => (k i).val))
include h n act hj hk

omit [∀ i, DecidableEq (G i)] in
theorem aligned :
    Word Γ (fun i => Solvable.reply (q i).u (some
      ⟨Sift.stabilizerList (o i).action (j i) (q i).gens,
        (q i).transporter (o i) (j i) (k i)⟩)) := by
  let ps := fun i => (q i).gens.map ((q i).u.prod (o i).action.toPerm)
  have hp : Scan.Batch Γ ps := Direct.Extension.paired (fun i => (q i).gens)
    (fun i => (q i).u) (fun i => (o i).action.toPerm) h.degree n h.labels act
  have header : Word Γ (fun i => Request.header (ps i)) :=
    h.degree.put.append (n.put.append hp)
  have req : Word Γ (fun i => Align.request (ps i) (j i) (k i)) :=
    header.append ((hj.add (Num.const _ 1)).put.append (hk.add (Num.const _ 1)).put)
  apply (Align.transport_word (ps := ps) (i := j) (j := k) req).congr
  intro i
  have he : Align.onList (q i).gens (o i).action (j i) (k i) = some
      ⟨Sift.stabilizerList (o i).action (j i) (q i).gens,
        (q i).transporter (o i) (j i) (k i)⟩ := by
    change ((o i).seek (q i).gens (j i) (k i)).map _ = _
    rw [(o i).seek_eq _ (q i).top]
    rfl
  unfold Align.reply
  have w := Align.onList_project (q i).gens (o i).action (j i) (k i) (q i).u
  rw [he] at w
  exact congrArg (Payload.cosetCodec _).option.put w

omit [∀ i, DecidableEq (G i)] in
theorem movement :
    Scan.Table Γ (fun i => (q i).u ((q i).transporter (o i) (j i) (k i))) ∧
      PermList Γ (fun i => ((o i).gens (q i).gens (q i).top (j i)).map
        fun t => (q i).u t.val) := by
  have z := Solvable.parts (fun i => (q i).u)
    (fun i => some ⟨Sift.stabilizerList (o i).action (j i) (q i).gens,
      (q i).transporter (o i) (j i) (k i)⟩) h.degree (h.aligned o n act j k hj hk)
  refine ⟨z.2,?_⟩
  apply Word.congr z.1
  intro i
  change (Codec.permutation _).list.put
    ((Sift.stabilizerList (o i).action (j i) (q i).gens).map (q i).u) = _
  rw [← (o i).gens_map _ (q i).top,List.map_map]
  rfl

theorem cell (hf : ∀ i, (q i).Failed (o i))
    (u : Marked Γ q (fun i => (o i).addr (j i)))
    (v : Marked Γ q (fun i => (o i).addr (k i))) :
    Scan.Table Γ (fun i => (q i).u ((q i).transporter (o i) (j i) (k i))) ∧
      Read Γ (fun i => (q i).cell (o i) (hf i) (j i) (k i)) := by
  obtain ⟨t,l⟩ := h.movement o n act j k hj hk
  exact ⟨t,h.install (fun i => ((o i).K (j i)).subtype) _
    (fun i g => (o i).fixed _ g.property) (fun i => ((o i).K (j i)).subtype_injective)
    (fun i => (o i).gens (q i).gens (q i).top (j i))
    (fun i => (o i).gens_top (q i).gens (q i).top (j i))
    (fun i => (q i).start (o i) (j i))
    (fun i => (q i).destination (o i) (j i) (k i))
    (fun i => (q i).positive (o i) (hf i) (j i)) u l
    (u.cut h.toView _ h.source) (h.destination o j k v t)⟩

omit n act hj hk in
theorem single (hf : ∀ i, (q i).Failed (o i)) (hs : ∀ i, (o i).count = 1)
    (u : Marked Γ q (fun i => (o i).addr (j i))) :
    Read Γ (fun i => (q i).single (o i) (hf i) (j i) (hs i)) :=
  h.install (fun i => MonoidHom.id (G i)) _ (fun i => (q i).fixes (o i) (j i) (hs i))
    (fun _ => Function.injective_id) (fun i => (q i).gens) (fun i => (q i).top)
    (fun i => (q i).start (o i) (j i))
    (fun i => ⟨(o i).value (q i).y.val (j i),
      (q i).invariant.cut_mem _ (q i).y.property⟩)
    (fun i => (q i).positive (o i) (hf i) (j i)) u h.labels
    (u.cut h.toView _ h.source) (u.cut h.toView _ h.target)

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components
