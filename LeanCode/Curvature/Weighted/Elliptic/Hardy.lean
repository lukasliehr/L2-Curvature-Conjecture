import Curvature.Weighted.Elliptic.Hardy.Test
import Curvature.Fourier.Background.MeasureRules

/-!
# Scalar Hardy inequality on the energy completion

For Lemma 16.9 take a subsequence of the common energy approximants
converging almost everywhere in the original metric volume. Fatou's
lemma then passes the weighted estimate to every representative.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Green (covectorLength)
open Green.Capacity (gradientSize)
open Harmonic (volumeMeasure)
open Hilbert
open Hilbert.ManifoldEnergy (SobolevBound Space tests)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {S : ℝ} {h : SobolevBound hg S}

omit [ConnectedSpace M] in
theorem test_energy (h : SobolevBound hg S) (t : tests M) :
    ‖Green.Energy.test h t‖ = gradientSize hg t := by
  rw [Green.Energy.norm_eq,gradientSize]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [Green.Energy.test_covector h t] with x hx
  rw [← Green.LapseEnergy.energy_length hg t.val]
  simp only [covectorLength,hx]

theorem hardy_of_ae (b : Space h) {f : M → ℝ} (he : ⇑b.value =ᵐ[A.μ] f) :
    MemLp (A.divWeight f) 2 A.μ ∧
      eLpNorm (A.divWeight f) 2 A.μ ≤ ENNReal.ofReal (A.hardyConstant S * ‖b‖) := by
  obtain ⟨t,ht,hv⟩ := b.approximate
  obtain ⟨σ,hσ,ha⟩ := (Fourier.convergence_representatives hv
    (fun n => Green.Energy.test_value h (t n)) he).2
  have hh (n : ℕ) : AEStronglyMeasurable (A.divWeight (t (σ n)).val) A.μ :=
    (t (σ n)).property.1.continuous.aestronglyMeasurable.div₀
      A.w_smooth.continuous.aestronglyMeasurable
  have hd : ∀ᵐ p ∂A.μ, Tendsto (fun n => A.divWeight (t (σ n)).val p)
      atTop (𝓝 (A.divWeight f p)) :=
    ha.mono fun p hp => hp.div_const _
  have hb : Tendsto (fun n => ENNReal.ofReal
      (A.hardyConstant S * ‖Green.Energy.test h (t (σ n))‖)) atTop
      (𝓝 (ENNReal.ofReal (A.hardyConstant S * ‖b‖))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((ht.norm.comp hσ.tendsto_atTop).const_mul _)
  have hl := (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) hh _ hd).trans
    ((liminf_le_liminf (u := fun n => eLpNorm (A.divWeight (t (σ n)).val) 2 A.μ)
      (v := fun n => ENNReal.ofReal (A.hardyConstant S * ‖Green.Energy.test h (t (σ n))‖))
      (.of_forall fun n => by rw [test_energy]; exact A.hardy_test h _)).trans_eq hb.liminf_eq)
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hh hd,hl.trans_lt ENNReal.ofReal_lt_top⟩,hl⟩

theorem hardy (b : Space h) :
    MemLp (A.divWeight b.value) 2 A.μ ∧
      (eLpNorm (A.divWeight b.value) 2 A.μ).toReal ≤ A.hardyConstant S * ‖b‖ := by
  obtain ⟨hm,hb⟩ := A.hardy_of_ae b EventuallyEq.rfl
  have hp := zero_le_one.trans (A.hardyConstant_one h.1)
  exact ⟨hm,ENNReal.toReal_le_of_le_ofReal (by positivity) hb⟩

end Curvature.Weighted.Elliptic.AtlasData
