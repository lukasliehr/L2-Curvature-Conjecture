import Curvature.Initial.RadialPlancherel.Profile

/-!
# Common exceptional directions for the radial transform

Lemma 30.16, `st:coarea:radial-plancherel` (iii). The quantifier
over the real line is inside the almost-everywhere statement on
the sphere, both for changes of representative and for linearity.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.RadialPlancherel.Data
open Angular (Sphere Space σ)
open Atoms.FourierScale (kernel)
open Coarea.Polar (radial)

variable {m : Multiplier} {h g : Space → ℂ} (d : Data m h) (e : Data m g)
include d

theorem congr (hg : Measurable g) (he : h =ᵐ[volume] g) : Data m g := by
  have ha : input m h =ᵐ[volume] input m g := by
    filter_upwards [he] with ξ hξ
    rw [input,input,hξ]
  refine ⟨d.multiplier,hg,d.first.congr ha,d.second.ae_eq ?_⟩
  filter_upwards [ha] with ξ hξ
  rw [weighted,weighted,hξ]

theorem profile_congr (hg : Measurable g) (he : h =ᵐ[volume] g) :
    ∀ᵐ w ∂σ, ∀ s, profile m h w s = profile m g w s := by
  filter_upwards [d.good,(d.congr hg he).good,ScalarAssembly.ray_ae d.borel hg he] with w hw hw' ha
  intro s
  rw [profile_apply hw,profile_apply hw']
  refine integral_congr_ae ?_
  filter_upwards [ha] with r hr
  simp only [φ,input,hr]

omit d in
private theorem input_linear (m : Multiplier) (h g : Space → ℂ) (a b : ℂ) :
    input m (a • h + b • g) = a • input m h + b • input m g := by
  funext ξ
  simp only [input,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

include e

theorem combine (a b : ℂ) : Data m (a • h + b • g) := by
  refine ⟨d.multiplier,(d.borel.const_smul a).add (e.borel.const_smul b),?_,?_⟩
  · rw [input_linear]
    exact (d.first.smul a).add (e.first.smul b)
  refine ((d.second.const_smul a).add (e.second.const_smul b)).ae_eq (.of_forall fun ξ => ?_)
  simp only [weighted,input_linear,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm (‖ξ‖:ℝ)]

theorem profile_linear (a b : ℂ) :
    ∀ᵐ w ∂σ, ∀ s, profile m (a • h + b • g) w s =
      a * profile m h w s + b * profile m g w s := by
  filter_upwards [d.good,e.good,(d.combine e a b).good] with w hw hw' hh
  intro s
  rw [profile_apply hh,profile_apply hw,profile_apply hw',← integral_const_mul,
    ← integral_const_mul,← integral_add ((line_integrable (d.slice hw).1 s).const_mul a)
      ((line_integrable (e.slice hw').1 s).const_mul b)]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [φ,input_linear,Pi.add_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  ring

end Curvature.Initial.RadialPlancherel.Data
