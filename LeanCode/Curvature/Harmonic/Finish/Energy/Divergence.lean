import Curvature.Harmonic.Finish.Energy.Regular

/-!
# Compact-source divergence and the pointwise equation

In `st:fd019-3:finish-chart`, integrate by parts on compact tests to
identify the source of the correction, and again to recover the
classical equation from the smooth flux. Test separation and continuity
remove the exceptional set in the latter step.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.Finish.Energy
open Sobolev
open Elliptic (Point Index Mat DotH1)
open Elliptic.QuotientEnergy
open RicciCoordinates (part)

variable {G P : X → X} {q : X → Mat}

private def div (G : X → X) (x : X) := ∑ a, part a (fun y => G y a) x

private theorem component (hG : ContDiff ℝ ∞ G) (a : Index) :
    ContDiff ℝ ∞ (fun y => G y a) := (contDiff_piLp 2).mp hG a

private theorem div_smooth (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (div G) :=
  ContDiff.sum fun a _ => ((component hG a).fderiv_right (by simp)).clm_apply contDiff_const

private theorem div_tests (hG : ContDiff ℝ ∞ G) (φ : Elliptic.Test ⊤) :
    (∫ x, div G x * φ x) = -(∫ x, ⟪G x,classicalGradient φ x⟫) := by
  have hd (a : Index) : HasWeakDeriv volume ⊤ [axis a]
      (fun x => G x a) (part a (fun y => G y a)) := smooth_weak (component hG a) _
  have hi (a : Index) (_ : a ∈ Finset.univ) :
      Integrable (fun x => part a (fun y => G y a) x * φ x) volume := by
    simpa only [smul_eq_mul, mul_comm (φ _)] using integrable_test_smul (hd a).target φ
  rw [pair_test (hG.continuous.locallyIntegrable.locallyIntegrableOn _) φ,
    ← Finset.sum_neg_distrib]
  simp only [div,Finset.sum_mul]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa only [List.length_singleton, pow_one, smul_eq_mul, mul_comm (φ _),neg_one_mul] using
    (hd a).equation φ

private theorem div_mem (hG : ContDiff ℝ ∞ G) (hk : HasCompactSupport G) :
    MemLp (div G) 2 volume := by
  refine (div_smooth hG).continuous.memLp_of_hasCompactSupport ?_
  apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport G) from hk)
  apply Function.support_subset_iff'.mpr
  intro x hx
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  refine Finset.sum_eq_zero fun a _ => ?_
  have he' : (fun y => G y a) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    he.mono fun _ h => congrArg (fun z : X => z a) h
  rw [part,he'.fderiv_eq,fderiv_const_apply,zero_apply]

theorem solve_flux {a b : ℝ} (h : Elliptic.WindowEnergy.Bounds q a b)
    (hP : ContDiff ℝ ∞ P) (hk : HasCompactSupport P) :
    ∃ v : DotH1 ℝ ℝ, Equation q v.gradient 0 P := by
  have hm : MemLp P 2 volume := hP.continuous.memLp_of_hasCompactSupport hk
  have hz : MemLp (0 : X → ℝ) (6/5) volume := MemLp.zero
  obtain ⟨S,_,_,_,hs⟩ := Elliptic.WindowEnergy.window_energy h hm hz (div_mem hP hk)
    (fun φ => by simpa using div_tests hP φ)
  let v := S.symm (Elliptic.WindowEnergy.functional (Elliptic.WindowEnergy.data hm hz))
  refine ⟨v,fun φ => ?_⟩
  have he := (hs v).mpr rfl φ
  rw [div_tests hP] at he
  simpa using he

theorem divergence_zero (hG : ContDiff ℝ ∞ G)
    (ht : ∀ φ : Elliptic.Test ⊤, (∫ x, ⟪G x,classicalGradient φ x⟫) = 0)
    (x : X) : ∑ a, part a (fun y => G y a) x = 0 := by
  have hc := (div_smooth hG).continuous
  have he := test_separation (Ω := ⊤) (μ := volume)
    (hc.locallyIntegrable.locallyIntegrableOn _) (fun φ => by
      rw [TopologicalSpace.Opens.coe_top, setIntegral_univ]
      simp only [smul_eq_mul,mul_comm (φ _)]
      rw [div_tests hG,ht,neg_zero])
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  exact congrFun (Measure.eq_of_ae_eq he hc continuous_zero) x

end Curvature.Harmonic.Finish.Energy
