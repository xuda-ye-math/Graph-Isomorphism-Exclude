module

public import GIMachine.First.Affine.Launch
public import Isomorphism.First.Caller.Primitive.Rebase

@[expose] public section

/-!
# Preparing an affine residual table

The image reconstructed by the front end is exactly the ordered
permutation image in the radical computation. Its size, the initial
factor and the scale are controlled by the primitive input reserve.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine

open GI.RAM GI.Tables GI.RAM.First.Affine
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p a : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (hd : 5 ≤ d) (x : Tables.Residual R t 10) (F : Fixed.First (Fixed.task x).image)
    (ha : IsMulCommutative F.U)

def front : Front := ⟨d,(t.packet R).encode,packet x.scope.base x.action x.restricted,
  F.gens.map (Fixed.task x).image.P.subtype⟩

def request : First.Affine.Request :=
  ⟨d,hd,(Fixed.task x).image,F,ha,adjustOutput x⟩

theorem start_eq : (front x F).output = (request hd x F ha).start := by
  have eq := image_eq (Fixed.task x) x.restricted
  have eq' := congrArg (fun z => z ++ adjustOutput x) eq
  simp only [First.Image.code,imageData,List.append_assoc] at eq'
  exact congrArg (fun z => Codec.nat.put ((Scales.mk d).r^2) ++
    (Codec.nat.put d ++ (Codec.nat.put (t.measure R) ++ z))) eq'

theorem input_eq : (request hd x F ha).input =
    Codec.nat.put (Scales.mk d).P ++ ((header x).query ++ adjustOutput x) := by
  simp only [request,First.Affine.Request.input,First.Affine.Request.body,header,
    First.Cap.Data.query,First.Cap.Data.suffix,imageData,List.append_assoc]
  rfl

def width (R : Numbered d p G) (t : Tables.Input G) := 2 * (span R t)^28

theorem fits (hx : x.Valid) :
    d+1 ≤ width R t ∧ (t.packet R).encode.length ≤ width R t ∧
    (front x F).input.length ≤ width R t ∧ (request hd x F ha).input.length ≤ width R t := by
  have h₁ := first_size x F
  have h₂ := adjust_size x hx
  have h₃ := header_size x
  have h₄ : span R t ≤ (span R t)^28 := Nat.le_self_pow (by decide) _
  have h₅ : d+1 ≤ span R t := by unfold span; omega
  have h₆ : (t.packet R).encode.length ≤ span R t := by unfold span Tables.Input.measure; omega
  change _ ∧ _ ∧ (firstData F ++ adjustOutput x).length ≤ _ ∧ _
  rw [input_eq,List.length_append,List.length_append,List.length_append,Codec.nat_length]
  unfold width
  omega

variable (deg : ℕ) (r : Rates) (aut : AutFamily a)
    (J : RadicalComputer r aut) (L : RefinementComputer)

theorem prepare_run (hx : x.Valid) (s : State) (hs : (localPort (deg+13)).prepared d s)
    (ht : s.reg (30+deg) = (t.packet R).encode) :
    RunsTo (Launch.program deg r aut J L) (s.set 0 (factorInput (Fixed.task x) F x.restricted))
      (s.set 0 ((request hd x F ha).output r aut))
      (Launch.coefficient deg r aut J L * (width R t + 1)^Launch.exponent deg r aut J L) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fits hd x F ha hx
  have hh : First.high (deg+13) (s.set 0 (front x F).input) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i (.inr hi)
  have hr := Launch.run deg r aut J L (front x F) (request hd x F ha) (start_eq hd x F ha)
    _ hh hs.2 (by rw [State.set_other _ (show 30+deg ≠ 0 by omega)]; exact ht)
    (State.set_here ..) (hs.1 2 (.inl (by decide))) (hs.1 3 (.inl (by decide)))
    (hs.1 4 (.inl (by decide))) (width R t) h₁ h₂ h₃ h₄
  rw [State.set_set] at hr
  exact hr

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine

