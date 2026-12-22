import Curvature.Optical.NormalRays.Antipodal
import Curvature.Optical.RayChart.Congruence

/-!
# The two tests of the ray theorem

For Theorem `st:active-optical:ray-chart:quantitative`. The square norms on the rays and the
initial sizes are transferred to an extended product and to the opposite sign. The test on
all shorter prefixes implies the test on the whole interval with the same constant, since the
square integrals over the prefixes increase to the one over the interval.
-/

open Filter MeasureTheory Set Manifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt identifyPlane)
open NormalData (Event Family antipodalTangent antipodalTangent_apply)
open Dispersive (angularD angularD_apply)

/-- Square norms over prefixes converge to the one over the closed or half-open interval. -/
theorem square_norm_limit {τ : ℝ} (hτ : 0 < τ) {I : Set ℝ} (hI : I = Icc 0 τ ∨ I = Ico 0 τ) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n < τ) ∧ ∀ f : ℝ → ℝ,
      Tendsto (fun n => eLpNorm f 2 (volume.restrict (Icc 0 (r n)))) atTop
        (𝓝 (eLpNorm f 2 (volume.restrict I))) := by
  obtain ⟨r,hm,hr,ht⟩ := exists_seq_strictMono_tendsto' hτ
  refine ⟨r,hr,fun f => ?_⟩
  have hu : ⋃ n, Icc 0 (r n) = Ico 0 τ := by
    ext t
    simp only [mem_iUnion,mem_Icc,mem_Ico]
    refine ⟨fun ⟨n,h0,h1⟩ => ⟨h0,h1.trans_lt (hr n).2⟩,fun ⟨h0,h1⟩ => ?_⟩
    obtain ⟨n,hn⟩ := (ht.eventually (Ioi_mem_nhds h1)).exists
    exact ⟨n,h0,le_of_lt hn⟩
  have hv : volume.restrict I = volume.restrict (Ico 0 τ) := by
    obtain rfl | rfl := hI
    exacts [Measure.restrict_congr_set Ico_ae_eq_Icc.symm,rfl]
  have hd : Monotone fun n => Icc 0 (r n) := fun _ _ h => Icc_subset_Icc_right (hm.monotone h)
  have hl : Tendsto (fun n => ∫⁻ t in Icc 0 (r n), ‖f t‖ₑ^(2:ℝ≥0∞).toReal) atTop
      (𝓝 (∫⁻ t in Ico 0 τ, ‖f t‖ₑ^(2:ℝ≥0∞).toReal)) := by
    rw [← hu,setLIntegral_iUnion_of_directed _ hd.directed_le]
    exact tendsto_atTop_iSup fun _ _ h => lintegral_mono_set (hd h)
  rw [hv]
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hl

variable {τ τ' m m' δ : ℝ} {I I' J : Set ℝ}

/-- The sum of the four square norms over J of the ray fields is at most δ on every ray. -/
def RayTest (P : Product τ m I) (U : Family) (J : Set ℝ) (δ : ℝ) : Prop :=
  ∀ (θ : Sphere) (F G : Event → Space), PrefixFlow I (P.velocity U θ) F G → ∀ x₀ : Space,
    rayNorm J F x₀ (fun p => P.chiNorm U p θ) + rayNorm J F x₀ (fun p => |P.d U p θ|) +
      rayNorm J F x₀ (fun p => P.dualNorm p θ (P.kappaBar U)) +
      rayNorm J F x₀ (fun p => P.dualNorm p θ (P.zeta U)) ≤ ENNReal.ofReal δ

/-- The sizes of the lapse and of the angular Gram form at time zero. -/
def InitialTest (P : Product τ m I) (U : Family) (δ : ℝ) : Prop :=
  ∀ x θ, |Real.log (P.b U (0,x) θ)| + ‖P.q U (0,x) θ‖ ≤ δ ∧ P.gramDefect U (0,x) θ ≤ δ

variable {P : Product τ m I} {P' : Product τ' m' I'} {U U' : Family}

theorem RayTest.mono (H : RayTest P U J δ) {K : Set ℝ} (hK : K ⊆ J) : RayTest P U K δ :=
  fun θ F G hF x₀ => by
    refine le_trans ?_ (H θ F G hF x₀)
    have hm := Measure.restrict_mono (μ := (volume : Measure ℝ)) hK le_rfl
    unfold rayNorm
    gcongr

/-- The test on all shorter prefixes gives the test on the whole interval. -/
theorem RayTest.of_prefixes (H : ∀ r, 0 < r → r < τ → RayTest P U (Icc 0 r) δ) :
    RayTest P U I δ := fun θ F G hF x₀ => by
  obtain ⟨r,hr,hl⟩ := square_norm_limit P.time.1 P.interval
  exact le_of_tendsto' ((((hl _).add (hl _)).add (hl _)).add (hl _))
    fun n => H (r n) (hr n).1 (hr n).2 θ F G hF x₀

/-- The test only depends on the phase over the set of times, up to relabelling the angles. -/
theorem RayTest.transfer (A : P.Extends P') (h : Phase P U) {s : Sphere → Sphere}
    (hU : ∀ θ, ∀ q ∈ P.slab, U (q.1,q.2,s θ) = U' (q.1,q.2,θ)) (hJ : J ⊆ I)
    (hm : MeasurableSet J) (H : RayTest P U J δ) : RayTest P' U' J δ := fun θ F' G' hF' x₀ => by
  obtain ⟨F,G,hF,-⟩ := (Phase.flow.{0} h (s θ)).2
  have he {f f' : Event → ℝ} (hf : ∀ p ∈ P.slab, f p = f' p) :
      rayNorm J F' x₀ f' = rayNorm J F x₀ f := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' hm).mpr (.of_forall fun t ht => ?_))
    change f' (t,F' (t,x₀)) = f (t,F (t,x₀))
    rw [A.flow (hU θ) hF hF' (hJ ht) x₀]
    exact (hf _ ⟨hJ ht,mem_univ _⟩).symm
  refine le_of_eq_of_le ?_ (H (s θ) F G hF x₀)
  rw [he fun p hp => (A.norms hp (hU θ)).1,he fun p hp => (A.norms hp (hU θ)).2.1,
    he fun p hp => (A.norms hp (hU θ)).2.2.1,he fun p hp => (A.norms hp (hU θ)).2.2.2]

/-! ### Angular derivatives -/

section Angle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F} {θ : Sphere}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) f (-θ))
include hf

theorem angularD_antipodal (v : planeAt θ) :
    angularD (fun ν => f (-ν)) θ v = angularD f (-θ) (antipodalTangent θ v) := by
  obtain ⟨u,rfl⟩ := (identifyPlane θ).surjective v
  have hn : ContMDiff (𝓡 2) (𝓡 2) ∞ (Neg.neg : Sphere → Sphere) := contMDiff_neg_sphere
  rw [antipodalTangent_apply,angularD_apply,angularD_apply]
  exact mfderiv_comp_apply θ hf ((hn θ).mdifferentiableAt (by simp)) u

theorem angularD_antipodal_norm : ‖angularD (fun ν => f (-ν)) θ‖ ≤ ‖angularD f (-θ)‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    rw [angularD_antipodal hf,← (antipodalTangent θ).norm_map v]
    exact (angularD f (-θ)).le_opNorm _

end Angle

theorem InitialTest.extend (A : P.Extends P') (h0 : (0:ℝ) ∈ I)
    (hU : ∀ θ, ∀ q ∈ P.slab, U (q.1,q.2,θ) = U' (q.1,q.2,θ)) (H : InitialTest P U δ) :
    InitialTest P' U' δ := fun x θ => by
  have hp : ((0:ℝ),x) ∈ P.slab := ⟨h0,mem_univ _⟩
  have hb : P'.b U' (0,x) = P.b U (0,x) := funext fun ν => (A.b hp (hU ν)).symm
  have hV : P'.V U' (0,x) = P.V U (0,x) := funext fun ν => (A.V hp (hU ν)).symm
  have hG : P'.gramDefect U' (0,x) θ = P.gramDefect U (0,x) θ := by
    rw [Product.gramDefect,Product.gramDefect,Product.G,Product.G,Product.W,Product.W,hV,A.h]
  rw [Product.q,hb,hG]
  exact H x θ

theorem InitialTest.antipodal (h : Phase P U) (h0 : (0:ℝ) ∈ I)
    (hU : ∀ θ, ∀ q ∈ P.slab, U (q.1,q.2,-θ) = U' (q.1,q.2,θ)) (H : InitialTest P U δ) :
    InitialTest P U' δ := fun x θ => by
  have hp : ((0:ℝ),x) ∈ P.slab := ⟨h0,mem_univ _⟩
  have A := Product.Extends.refl P
  have hb : P.b U' (0,x) = fun ν => P.b U (0,x) (-ν) := funext fun ν => (A.b hp (hU ν)).symm
  have hV : P.V U' (0,x) = fun ν => P.V U (0,x) (-ν) := funext fun ν => (A.V hp (hU ν)).symm
  obtain ⟨h1,h2⟩ := H x (-θ)
  have hl := P.angle_differentiable (f := fun p ν => Real.log (P.b U p ν)) (-θ) hp
    (h.smooth_logb (-θ))
  have hv := P.angle_differentiable (-θ) hp (h.smooth_V (-θ))
  refine ⟨?_,Product.gramDefect_le (norm_nonneg _ |>.trans h2) fun v w => ?_⟩
  · rw [Product.q,hb]
    exact (add_le_add_right (angularD_antipodal_norm hl) _).trans h1
  · have hW (v : planeAt θ) : P.W U' (0,x) θ v = P.W U (0,x) (-θ) (antipodalTangent θ v) := by
      rw [Product.W,hV]
      exact angularD_antipodal hv v
    rw [Product.G_apply,hW,hW,← (antipodalTangent θ).norm_map v,← (antipodalTangent θ).norm_map w,
      ← (antipodalTangent θ).inner_map_map v w]
    exact (Product.gramDefect_apply (P := P) _ _).trans (by gcongr)

end Curvature.Optical.NormalizedPhase
