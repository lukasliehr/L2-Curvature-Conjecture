import Curvature.LowReference.Prefix.CurvatureCurrent
import Curvature.Strategy.Provisional.Ordinary.Flux

/-!
# The energy of the leaves and the flux through the characteristic faces

For `st:fd180-2:curvature`. The function `w = -σu_σ(·,θ)` of a pair of phases is optical, its
generator is `L_σ`, and the measure of its level is `n dt dA_t` on the face. The regional balance
over `[0,t]` with the initial cap gives the energy of every leaf and the flux through every face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse.Framed.BalanceData

open Angular (Space Sphere)
open Bel (ChartPoint)
open Dispersive.Rays (TransportedDatum)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Strategy.Provisional (PhasePair faceArea faceMeasure)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {s Λ K : ℝ} {B : Framed s} (D : B.BalanceData Λ K)

/-- The bound of the balance: the initial energy, the acceleration and `Q_{ij00}k^{ij}`. -/
def bound (a m : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1/8) * B.leafSize 0 2 B.R ^ 2 +
  (ENNReal.ofReal (3*a) * ENNReal.ofReal (1/8 * m^2 * s) +
    3 * ∫⁻ p in slab s, ‖B.belSecond p‖ₑ ∂D.toProduct.dV)

/-- The energy of every leaf. -/
theorem leaf_energy {a m t : ℝ} (ha₀ : 0 ≤ a) (ha : ∀ z ∈ slab s, len B.aa z ≤ a) (hm₀ : 0 ≤ m)
    (hm : ∀ t ∈ Icc 0 s, B.leafSize t 2 B.R ≤ ENNReal.ofReal m) (ht : t ∈ Ioc 0 s) :
    ENNReal.ofReal (1/8) * B.leafSize t 2 B.R ^ 2 ≤ D.bound a m := by
  let R : D.toProduct.Region := ⟨0,t,le_rfl,ht.1,ht.2,none⟩
  have h := D.region_balance R ha₀ ha hm₀ hm
  have hc : R.cap R.s = univ := (R.whole rfl).1 _
  rw [hc,Measure.restrict_univ] at h
  exact ((D.energy_leaf ⟨ht.1.le,ht.2⟩).symm.trans_le le_self_add).trans h

section Pair
variable (Q : PhasePair B) (hS : s ≤ 1) (σ : Sign) (θ : Sphere) (c : ℝ)
include hS

/-- The function `w = -σu_σ(·,θ)`, with `Tw = |∇w| > 0`. -/
def optical : D.toProduct.OpticalFunction where
  w := ((Q.transported hS D.vacuum D.maximal).phase σ).phase θ
  smooth := .of_charts fun t ht x => ⟨chartAt Space x,chart_mem_maximalAtlas x,
    mem_chart_source Space x,(Q.phase_slab σ θ (t,x) ⟨ht,mem_univ _⟩).postcomp
      (a := fun r => -(σ.val * r)) ⟨ht,mem_univ _⟩ isOpen_univ (mem_univ _)
        (contDiff_const.mul contDiff_id).neg.contDiffOn⟩
  equation y hy := ((Q.transported hS D.vacuum D.maximal).phase σ).rate_eq hy.1 (mem_univ θ)
  positive y hy := by
    let T := Q.transported hS D.vacuum D.maximal
    have h := (T.phase σ).positive y hy.1 θ (mem_univ θ)
    exact ((T.phase σ).rate_eq hy.1 (mem_univ θ)).le.trans_lt' h

/-- The generator of the levels is `L_σ`. -/
theorem optical_generator {p : ChartPoint} (hp : p ∈ slab s) :
    (D.optical Q hS σ θ).generator p = Q.L σ θ p := by
  let T := Q.transported hS D.vacuum D.maximal
  rw [← Strategy.Provisional.generator_eq Q hS D.vacuum D.maximal σ θ hp.1]
  have hr := (T.phase σ).rate_eq (θ := θ) hp.1 (mem_univ θ)
  refine (sub_eq_add_neg _ _).trans (congrArg (T.slab.T p + ·) (Prod.ext neg_zero ?_))
  exact congrArg (fun r => -(r⁻¹ • (T.phase σ).gradU p θ)) hr.symm

/-- The measure of the level `w = -c` is the measure of the face `{σu_σ = c}`. -/
theorem optical_face : (D.optical Q hS σ θ).faceMeasure (-c) 0 s =
    faceMeasure (Q.transported hS D.vacuum D.maximal) σ θ c s := by
  let T := Q.transported hS D.vacuum D.maximal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  refine ((D.optical Q hS σ θ).lintegral_faceMeasure (c := -c) (r := 0) (s := s) le_rfl le_rfl
    hf).trans (Eq.trans ?_ (Strategy.Provisional.lintegral_faceMeasure T σ θ c le_rfl hf).symm)
  rw [restrict_Ioo_eq_restrict_Icc]
  refine lintegral_congr fun t => ?_
  have hA : faceArea T σ θ c t = (D.optical Q hS σ θ).sectionArea (-c) t :=
    (TransportCap.area_phase (T.phase σ) (mem_univ θ) t (-c)).symm
  rw [hA]
  exact lintegral_congr fun x => mul_comm _ _

/-- The square of the flux as an integral over the face. -/
theorem flux_square : ENNReal.ofReal (1/4) * Q.flux σ θ (σ.val*c) 0 ^ 2 =
    ∫⁻ p, ENNReal.ofReal (1/4 * ∑ a, Q.RL σ θ p a ^ 2)
      ∂(D.optical Q hS σ θ).faceMeasure (-c) 0 s := by
  have hf : eLpNorm (fun p => arrayNorm (Q.RL σ θ p)) 2
      (faceMeasure (Q.transported hS D.vacuum D.maximal) σ θ c s) = Q.flux σ θ (σ.val*c) 0 := by
    rw [Strategy.Provisional.eLpNorm_face,PhasePair.flux]
    have hu : {q : B.times × Space | q.1.val ∈ Icc 0 s} = univ :=
      eq_univ_of_forall fun q => q.1.property
    rw [hu,Measure.restrict_univ]
    rfl
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := fun p => arrayNorm (Q.RL σ θ p))
    (μ := faceMeasure (Q.transported hS D.vacuum D.maximal) σ θ c s) (p := 2) (by norm_num)
  simp only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat] at h
  rw [D.optical_face Q hS,← hf,h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_mul (by norm_num),Real.enorm_of_nonneg (arrayNorm_nonneg _),
    ← ENNReal.ofReal_pow (arrayNorm_nonneg _),arrayNorm_sq]

/-- The flux through every face. -/
theorem face_flux {a m : ℝ} (ha₀ : 0 ≤ a) (ha : ∀ z ∈ slab s, len B.aa z ≤ a) (hm₀ : 0 ≤ m)
    (hm : ∀ t ∈ Icc 0 s, B.leafSize t 2 B.R ≤ ENNReal.ofReal m) :
    ENNReal.ofReal (1/4) * Q.flux σ θ c 0 ^ 2 ≤ D.bound a m := by
  let R : D.toProduct.Region := (D.optical Q hS σ θ).region (-(σ.val*c)) le_rfl B.length le_rfl
  have h := D.region_balance R ha₀ ha hm₀ hm
  have hc : σ.val * (σ.val*c) = c := by
    have hs := TransportedDatum.sign_sq σ
    linear_combination c * hs
  have hf := D.flux_square Q hS σ θ (σ.val*c)
  rw [hc] at hf
  refine (le_of_eq (hf.trans (lintegral_congr_ae ?_))).trans (le_add_self.trans h)
  filter_upwards [R.faceMeasure_carrier] with p hp
  have hz : p ∈ slab s := ⟨⟨hp.2.1.le,hp.2.2.le⟩,mem_univ _⟩
  have hg : R.generator p = Q.L σ θ p := D.optical_generator Q hS σ θ hz
  rw [hg]
  rfl

end Pair
end Curvature.Optical.Lapse.Framed.BalanceData
