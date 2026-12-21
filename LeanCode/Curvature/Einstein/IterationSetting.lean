import Curvature.Einstein.IterationSetting.Speed
import Curvature.Einstein.CanonicalData.Diagonal
import Curvature.Einstein.Cauchy
import Curvature.Weighted.Identification

/-!
# Norms, orientation and coefficient bounds for iteration

Definition `st:einstein-b:setting`. The component-sum convention is
separate from the Euclidean quadratic norm in the wave energy. Sobolev
derivatives use a single term for each multi-index. The spectral extrema
and the uniform speed are `Region.time_extrema`, `Region.space_extreme`
and `Region.system_bounds` on the outer member of the pair.
-/

open Filter MeasureTheory Module Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

namespace Iteration

open Weighted (JetIndex vol derivative LocalSobolev MemSobolev)
abbrev Domain := Sobolev.Domain 3

variable {ι : Type*} [Fintype ι] (Ω : Weighted.Region)

def componentLp (f : ι → Domain → ℝ) (p : ℝ≥0∞) := ∑ i, eLpNorm (f i) p (vol Ω)

def componentHs (m : ℕ) (f : ι → Domain → ℝ) :=
  (∑ i, ∑ α : JetIndex m, eLpNorm (derivative Ω α.val (f i)) 2 (vol Ω) ^ 2) ^ (1/2:ℝ)

theorem componentLp_top (f : ι → Domain → ℝ) :
    componentLp Ω f ⊤ = ∑ i, essSup (fun x => ‖f i x‖ₑ) (vol Ω) := by
  simp only [componentLp,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]

theorem componentLp_congr {f g : ι → Domain → ℝ} (p : ℝ≥0∞)
    (he : ∀ i, f i =ᵐ[vol Ω] g i) : componentLp Ω f p = componentLp Ω g p :=
  Finset.sum_congr rfl fun i _ => eLpNorm_congr_ae (he i)

theorem componentHs_sq (m : ℕ) (f : ι → Domain → ℝ) :
    componentHs Ω m f ^ 2 =
      ∑ i, ∑ α : JetIndex m, eLpNorm (derivative Ω α.val (f i)) 2 (vol Ω) ^ 2 := by
  rw [componentHs,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem componentHs_congr {f g : ι → Domain → ℝ} {m : ℕ}
    (hf : ∀ i, LocalSobolev Ω m (f i)) (he : ∀ i, f i =ᵐ[vol Ω] g i) :
    componentHs Ω m f = componentHs Ω m g := by
  apply congrArg (· ^ (1/2:ℝ))
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
    congrArg (· ^ 2) (eLpNorm_congr_ae ((hf i).derivative_congr (he i) α))

theorem componentHs_finite {m : ℕ} {f : ι → Domain → ℝ} (hf : ∀ i, LocalSobolev Ω m (f i)) :
    componentHs Ω m f < ⊤ ↔ ∀ i, MemSobolev Ω m (f i) := by
  simp only [componentHs,ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ) < 1/2),
    ENNReal.sum_lt_top,Finset.mem_univ,forall_const,Weighted.MemSobolev,
    Weighted.unweightedNorm,Weighted.unweightedSq,hf,true_and]

theorem componentHs_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {f : Domain → E} (hf : LocalSobolev Ω m f)
    (b : OrthonormalBasis ι ℝ E) :
    componentHs Ω m (fun i => Weighted.coordinate b i ∘ f) = Weighted.unweightedNorm Ω m f := by
  rw [Weighted.unweightedNorm,Weighted.unweightedSq_coordinates b hf]
  rfl

theorem quadratic_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Domain → E} (hf : AEStronglyMeasurable f (vol Ω)) (b : OrthonormalBasis ι ℝ E) :
    eLpNorm f 2 (vol Ω) ^ 2 = ∑ i, eLpNorm (Weighted.coordinate b i ∘ f) 2 (vol Ω) ^ 2 :=
  Weighted.eLpNorm_sq_coordinates b hf

/-- Derivatives of Banach-valued curves include the two time faces. -/
def timeDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f : ℝ → E) := derivWithin f (Icc a b)

theorem canonical_pair_diag {Λ : ℝ} (hΛ : 1 ≤ Λ) {a : Sym 3}
    (ha : ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ a.val *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ a.val *ᵥ v.ofLp ≤ Λ * ‖v‖^2) :
    (canonical hΛ).Pair (canonical (show 1 ≤ 2*Λ from by linarith)) ∧
      CanonicalData.diag a ∈ (canonical hΛ).carrier :=
  ⟨canonical_pair hΛ,CanonicalData.diag_mem hΛ ha⟩

end Iteration

/-- Time orientation in the reduced coordinates. -/
def futureTimelike (z : Sym 4) (v : Vec 4) : Prop :=
  v ⬝ᵥ z.val *ᵥ v < 0 ∧ (Pi.single (0 : Fin 4) (1 : ℝ)) ⬝ᵥ z.val *ᵥ v < 0

theorem Region.time_future (L : Region) {z : Sym 4} (hz : z ∈ L.carrier) :
    let T := Pi.single (0 : Fin 4) (1 : ℝ)
    futureTimelike z T := by
  have H := (L.signature hz).2.2.1
  simpa [futureTimelike] using H

end Curvature.Einstein
