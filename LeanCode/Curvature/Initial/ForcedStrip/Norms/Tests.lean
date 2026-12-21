import Curvature.Initial.ForcedStrip.Norms.OrderZero

/-!
# Compact graph tests and the area action

In (S4) of `st:initial-angular:setting` a graph test is specified
by its horizontal representative. Moving the area density to the
test is reversible. Duality then defines the same action at each
negative order and ordinary integration for function inputs.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz)

def testProduct (a : Plane → ℂ) (ha : ContDiff ℝ ∞ a) (φ : Test 2 ℂ) : Test 2 ℂ :=
  ⟨fun y => a y * φ y,ha.mul φ.contDiff,φ.hasCompactSupport.mul_left,subset_univ _⟩

theorem testProduct_apply (a : Plane → ℂ) (ha : ContDiff ℝ ∞ a) (φ : Test 2 ℂ) (y : Plane) :
    testProduct a ha φ y = a y * φ y := rfl

theorem testProduct_bijective (a : Plane → ℂ) (ha : ContDiff ℝ ∞ a) (hn : ∀ y, a y ≠ 0) :
    Function.Bijective (testProduct a ha) := by
  refine ⟨fun φ ψ h => ?_,fun φ => ⟨testProduct _ (ha.inv hn) φ,?_⟩⟩
  · ext y
    exact mul_left_cancel₀ (hn y) (congrArg (fun t : Test 2 ℂ => t y) h)
  · ext y
    rw [testProduct_apply,testProduct_apply,Pi.inv_apply,mul_inv_cancel_left₀ (hn y)]

variable {CL ε s : ℝ} {g k : Field} (h : S1 CL ε g k) (F : Phase) (w : Sphere)
    (hs : s ∈ times 2)

include h hs in
theorem complex_density : ContDiff ℝ ∞ (fun y => (F.rho g w s y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (density_smooth h F w hs).1

def areaTest := testProduct _ (complex_density h F w hs)

theorem areaTest_bijective : Function.Bijective (areaTest h F w hs) :=
  testProduct_bijective _ _ (fun y =>
    Complex.ofReal_ne_zero.mpr ((density_smooth h F w hs).2 y).ne')

def areaAction {ρ : ℝ} (u : Horizontal ρ) (φ : Test 2 ℂ) :=
  Hs.action ρ u (schwartz (areaTest h F w hs φ))

theorem areaAction_dual {ρ : ℝ} (u : Horizontal (-ρ)) (φ : Test 2 ℂ) :
    areaAction h F w hs u φ =
      Hs.bilinearDuality ρ 2 u (Hs.ofSchwartz ρ (schwartz (areaTest h F w hs φ))) :=
  (Hs.bilinearDuality_action _ _).symm

theorem areaAction_eq {ρ : ℝ} {u : Horizontal ρ} {f : Plane → ℂ}
    (hu : Represents f u) (φ : Test 2 ℂ) :
    areaAction h F w hs u φ = ∫ y, φ y * f y ∂F.chartArea g w s := by
  obtain ⟨hc,hp⟩ := density_smooth h F w hs
  rw [areaAction,hu.action,Phase.chartArea,EntireGraph.chartArea,
    integral_withDensity_eq_integral_toReal_smul hc.continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [areaTest,testProduct_apply]
  rw [ENNReal.toReal_ofReal (hp y).le,Complex.real_smul,mul_assoc]

theorem pullback_tests (s : ℝ) (φ : Test 2 ℂ) :
    ∃ f : Ambient → ℂ, ContDiff ℝ ∞ f ∧ ∀ y, f (F.X w (s,y)) = φ y := by
  refine ⟨φ ∘ F.foot w,φ.contDiff.comp (EntireGraph.foot_smooth _),fun y => ?_⟩
  rw [Function.comp_apply,F.foot_X]

end Curvature.Initial.ForcedStrip.Norms
