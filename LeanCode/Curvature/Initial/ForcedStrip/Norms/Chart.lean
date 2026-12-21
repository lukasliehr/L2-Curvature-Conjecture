import Curvature.Initial.ForcedStrip.Norms.Tests

/-!
# The scalar class on the geometric graph

For item (S4) of `st:initial-angular:setting`, the graph carries
the copy of the horizontal space with its unchanged norm.
Pullback identifies the full compact test spaces, including
the support condition on the geometric leaf.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz)

variable (F : Phase) (w : Sphere) {s : ℝ} (hs : s ∈ times 2)

def chart : Plane ≃ₜ F.P w s where
  toFun y := ⟨F.X w (s,y),F.mem w ⟨hs,mem_univ _⟩,F.u_X w ⟨hs,mem_univ _⟩⟩
  invFun x := F.foot w x.val
  left_inv y := F.foot_X w _
  right_inv x := by
    apply Subtype.ext
    have hh := F.X_labels w x.property.1
    rw [Phase.labels,x.property.2] at hh
    exact hh
  continuous_toFun := (F.chart w hs).1.continuous.subtype_mk _
  continuous_invFun := (F.chart w hs).2.1.continuous.comp continuous_subtype_val

def LeafTest := {f : F.P w s → ℂ // HasCompactSupport f ∧ ContDiff ℝ (∞:ℕ∞ω)
  (f ∘ chart F w hs)}

def testEquiv : LeafTest F w hs ≃ Test 2 ℂ where
  toFun f := ⟨f.val ∘ chart F w hs,f.property.2,f.property.1.comp_homeomorph _,subset_univ _⟩
  invFun φ := ⟨φ ∘ (chart F w hs).symm,φ.hasCompactSupport.comp_homeomorph _,
    by simpa only [Function.comp_assoc,Homeomorph.symm_comp_self,Function.comp_id] using φ.contDiff⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.val ((chart F w hs).apply_symm_apply x))
  right_inv φ := by
    ext y
    exact congrArg φ ((chart F w hs).symm_apply_apply y)

theorem graph_tests_dense (ρ : ℝ) :
    DenseRange (fun φ => Hs.ofSchwartz ρ (schwartz (testEquiv F w hs φ))) := by
  intro u
  refine closure_mono ?_ (tests_dense ρ u)
  rintro _ ⟨φ,hφ,rfl⟩
  let ψ : Test 2 ℂ := ⟨φ,φ.smooth ⊤,hφ,subset_univ _⟩
  refine ⟨(testEquiv F w hs).symm ψ,?_⟩
  dsimp only
  rw [Equiv.apply_symm_apply]
  exact congrArg (Hs.ofSchwartz ρ) (show schwartz ψ = φ by ext; rfl)

theorem graph_action {CL ε : ℝ} {g k : Field} (h : S1 CL ε g k) {ρ : ℝ}
    {u : Horizontal ρ} {f : F.P w s → ℂ} (hu : Represents (f ∘ chart F w hs) u)
    (φ : LeafTest F w hs) :
    areaAction h F w hs u (testEquiv F w hs φ) =
      ∫ y, φ.val (chart F w hs y) * f (chart F w hs y) ∂F.chartArea g w s :=
  areaAction_eq h F w hs hu _

end Curvature.Initial.ForcedStrip.Norms
