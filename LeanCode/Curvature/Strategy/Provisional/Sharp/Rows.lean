import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds
import Curvature.Strategy.Provisional.Sharp.Fields

/-!
# Energies, traces, flux and rays of a graph face

For Lemma `st:fd152-2:sharp`. On every level of the graph branch the coordinate energy `E₁` costs
`√(2D)` times the physical energy, since `dt dy ≤ 2D n dt dA_t` and `|D_tF| = n|∇^P_LF|`. The strong
traces are at most the maximal norms in the graph labels, the flux row is the physical one, and
the essential ray suprema are at most the pointwise ones.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.PrefixLabels

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open FaceChart (stripMeasure stripMeasure_eq)
open Optical
open Optical.Bootstrap (scalarField)
open Optical.NormalData (Event Sign)
open Sharp.Frame (SlabField)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {k : ℕ}
  {F : SlotField k} {G : SlabField 0 k}

/-! ### Energies and strong traces -/

/-- The coordinate energy of a screen field on a level of the branch. -/
theorem branch_energy (hF : (T.phase σ).ScreenTensor θ F)
    (hG : EqOn G ((L.graphChart σ θ).planeField c F) 𝓧) :
    ((L.branch H σ θ).chart c).E₁ G ≤ ENNReal.ofReal √(2*D) * faceEnergy T σ θ c S F := by
  have hD : D ≤ Bootstrap.ratio (max D Λ) := (le_max_left _ _).trans (Bootstrap.le_ratio _)
  refine (chart_energy_congr (L.chartOf H σ θ c hD (Bootstrap.two_le_ratio _)) hG).trans_le ?_
  refine (L.chartOf_energy H σ θ c hD (Bootstrap.two_le_ratio _) hF).trans ?_
  exact mul_le_mul_right (le_self_add.trans le_self_add) _

/-- The strong trace is at most the maximal norm in the graph labels. -/
theorem branch_strong (hG : EqOn G ((L.graphChart σ θ).planeField c F) 𝓧) :
    Sharp.xt S 2 ⊤ (((L.branch H σ θ).chart c).length G) ≤
      (L.graphChart σ θ).maxNorm c S (fieldLength T σ θ F) := by
  refine eLpNorm_mono_enorm fun y => ?_
  rw [enorm_eq_self,enorm_eq_self,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hz : ((t,y) : ℝ × R₂) ∈ 𝓧 := ⟨ht,mem_univ _⟩
  rw [chart_length_congr _ (hG hz),
    L.length_chart H σ θ c ((L.branch H σ θ).chart c) (fun _ _ => rfl) F hz,
    Real.enorm_eq_ofReal_abs]
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
    ENNReal.ofReal |fieldLength T σ θ F ((L.graphChart σ θ).face c (t,y))|) t ht

/-! ### The flux -/

/-- The measure `n√det γ dt dy` of the branch. -/
theorem branch_measure : (L.branch H σ θ).measure c = (stripMeasure S).withDensity
    fun p => ENNReal.ofReal ((L.graphChart σ θ).bulkDensity c p) := by
  let G := (L.branch H σ θ).geometry c
  have hm : MeasurableSet (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := measurableSet_Icc.prod .univ
  have hs : Sharp.slab S = volume.restrict (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := stripMeasure_eq S
  have hJ : AEMeasurable (fun z => ENNReal.ofReal (G.J z)) (Sharp.slab S) := by
    rw [hs]
    exact (G.J_smooth.continuousOn.aemeasurable hm).ennreal_ofReal
  have hn : AEMeasurable (fun z => ENNReal.ofReal (G.n z)) (Sharp.slab S) := by
    rw [hs]
    exact (G.n_smooth.continuousOn.aemeasurable hm).ennreal_ofReal
  refine (withDensity_mul₀ hJ hn).symm.trans ?_
  refine withDensity_congr_ae ((strip_ae S).mono fun z hz => ?_)
  change ENNReal.ofReal (G.J z) * ENNReal.ofReal (G.n z) = _
  rw [← ENNReal.ofReal_mul (G.J_pos hz).le,mul_comm]
  exact congrArg ENNReal.ofReal (congrArg₂ (· * ·) rfl
    (congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => √m.det) (L.branch_gram H σ θ c hz)))

/-- A square norm on the branch is the bulk norm on the physical face. -/
theorem branch_norm {m : ℝ × R₂ → ℝ} {m' : Event → ℝ}
    (hm : ∀ z ∈ 𝓧, |m z| = |m' ((L.graphChart σ θ).face c z)|) :
    eLpNorm m 2 ((L.branch H σ θ).measure c) = eLpNorm m' 2 (faceMeasure T σ θ c S) := by
  rw [(L.graphChart σ θ).eLpNorm_faceMeasure c m' 2,L.branch_measure H σ θ c]
  exact eLpNorm_congr_norm_ae ((withDensity_absolutelyContinuous _ _).ae_le
    ((strip_ae S).mono hm))

theorem branch_tensor (hG : ∀ z ∈ 𝓧, G z = (L.graphChart σ θ).planeField c F z) :
    eLpNorm ((L.setting H σ θ c).length G) 2 ((L.branch H σ θ).measure c) =
      bulkNorm T σ θ c S 2 F :=
  L.branch_norm H σ θ c fun z hz => congrArg abs (Eq.trans
    (congrArg (Tensor.metricNorm ((L.setting H σ θ c).flat z)) (hG z hz))
      (L.length_setting H σ θ c F hz))

theorem branch_scalar {f : ℝ × R₂ → ℝ} {a : Event → ℝ}
    (ha : ∀ z ∈ 𝓧, f z = a ((L.graphChart σ θ).face c z)) :
    eLpNorm f 2 ((L.branch H σ θ).measure c) =
      bulkNorm T σ θ c S 2 fun p => Dispersive.Rays.scalar _ (a p) :=
  L.branch_norm H σ θ c fun z hz => by rw [size_scalar,abs_abs,ha z hz]

/-- The five curvature norms of the branch are the ones on the physical face. -/
theorem branch_flux : (L.branch H σ θ).flux c = fluxRow T o σ θ c S := by
  have h₁ := L.branch_tensor H σ θ c (G := (L.setting H σ θ c).α) (F := alphaField T σ θ)
    fun z hz => L.alpha_eq H σ θ c hz
  have h₂ := L.branch_tensor H σ θ c (G := (L.setting H σ θ c).β) (F := betaField T σ θ)
    fun z hz => L.beta_eq H σ θ c hz
  have h₃ := L.branch_scalar H σ θ c (f := (L.setting H σ θ c).ρ)
    (a := fun p => (T.phase σ).rho p θ) fun z hz => L.rho_eq H σ θ c hz
  have h₄ := L.branch_scalar H σ θ c (f := (L.branch H σ θ).sigma c)
    (a := fun p => (T.phase σ).sigma o p θ) fun z hz => L.sigma_eq H σ θ c hz
  have h₅ := L.branch_tensor H σ θ c (G := (L.branch H σ θ).betaBar c) (F := betaBarField T σ θ)
    fun z hz => L.betaBar_eq H σ θ c hz
  have h₀ : (L.branch H σ θ).flux c =
      eLpNorm ((L.setting H σ θ c).length (L.setting H σ θ c).α) 2 ((L.branch H σ θ).measure c) +
      eLpNorm ((L.setting H σ θ c).length (L.setting H σ θ c).β) 2 ((L.branch H σ θ).measure c) +
      eLpNorm (L.setting H σ θ c).ρ 2 ((L.branch H σ θ).measure c) +
      eLpNorm ((L.branch H σ θ).sigma c) 2 ((L.branch H σ θ).measure c) +
      eLpNorm ((L.setting H σ θ c).length ((L.branch H σ θ).betaBar c)) 2
        ((L.branch H σ θ).measure c) := rfl
  rw [h₀,h₁,h₂,h₃,h₄,h₅]
  rfl

/-! ### The rays -/

/-- The essential ray suprema of the branch are at most the pointwise ones. -/
theorem branch_rays : (L.branch H σ θ).rays c ≤ rayRow T σ θ c S := by
  have hD : D ≤ Bootstrap.ratio (max D Λ) := (le_max_left _ _).trans (Bootstrap.le_ratio _)
  have hq {k : ℕ} {G : SlabField 0 k} {F : SlotField k}
      (hG : ∀ z ∈ 𝓧, G z = (L.graphChart σ θ).planeField c F z) :
      ((L.branch H σ θ).chart c).Q G ≤ rayNorm T σ θ c S F :=
    (chart_rays_congr (L.chartOf H σ θ c hD (Bootstrap.two_le_ratio _)) hG).trans_le
      (L.chartOf_rays H σ θ c hD (Bootstrap.two_le_ratio _) F)
  exact add_le_add (add_le_add (add_le_add (hq fun z hz => L.chi_eq H σ θ c hz)
    (hq fun z hz => L.defect_eq H σ θ c hz)) (hq fun z hz => L.kappaBar_eq H σ θ c hz))
      (hq fun z hz => L.zeta_eq H σ θ c hz)

end Curvature.Strategy.Provisional.PrefixLabels
