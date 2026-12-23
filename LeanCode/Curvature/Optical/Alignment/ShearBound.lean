import Curvature.Optical.Alignment.ComponentBoundCap
import Curvature.Optical.Alignment.Shear.Localized

/-!
# The localized angular shear bound

Lemma `st:fd115-3:shear`. The cut shear `ϑ_mC_v` of a face solves a matrix transport equation whose
sources and coefficients are of size η, so its block norm `𝒳_∞` is at most `Cη`. The comparison of
blocks gives the planar norm `𝓑⁰` and the Besov norm on every leaf. For `S = 0` the bound of the
initial slice gives all claims.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant)
open Bootstrap.Integrated (coeffCost)
open Fourier.ProductL2 (slice slice_eq)
open Optical.NormalData (Sign)
open PlanarTransport
open Planar.Bands (Pq comparisonCost fixedRealFourier realFourier)
open Sharp (Cutoff slab)
open Sharp.Frame (SlabField Smooth frameFactor)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {Λ S K η : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-- The cost of the cut initial slice in the block norm. -/
def startCost (K Λ : ℝ) : ℝ :=
  Massive.Arrays.bulkCost (1/2) * (cutCost (graphConstant K Λ) * frameFactor K (0+2) (1/2))

/-- The size of the matrix action in the absorption. -/
def actionSize (K : ℝ) : ℝ := coeffCost ScreenLists.act * matrixConstant K

/-- The constant of the block norm of the cut shear. -/
def shearCost (p : Heat.Profiles) (K Λ : ℝ) : ℝ :=
  pieceCost (actionSize K) (pieces (actionSize K)) * (startCost K Λ * K + sourceConstant p K Λ)

theorem startCost_nonneg (hK : 0 < K) (hG : 0 ≤ graphConstant K Λ) : 0 ≤ startCost K Λ := by
  have hs : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h₁ := (cutCost_pos hG).le
  have h₂ := (Sharp.Frame.frameFactor_pos hK (0+2) hs).le
  have h₃ := zero_le_one.trans (Massive.Arrays.one_le_bulkCost hs.1)
  unfold startCost
  positivity

theorem matrixConstant_nonneg (hK : 0 < K) : 0 ≤ matrixConstant K := by
  have c₁ := (Planar.componentCost_pos hK 0 2).le
  have c₂ := (Planar.componentCost_pos hK 0 0).le
  have c₃ := (ScreenEnergy.traceFactor_pos hK 0 2).le
  have c₄ := (ScreenEnergy.traceFactor_pos hK 0 0).le
  have c₅ : 0 ≤ lapseFour K := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (ScreenEnergy.traceFactor_pos hK 0 1).le hK.le)
  unfold matrixConstant
  positivity

theorem sourceConstant_nonneg (p : Heat.Profiles) (hK : 1 ≤ K) (hN : 0 ≤ normalConstant K Λ) :
    0 ≤ sourceConstant p K Λ := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have c₁ := derivativeCost_nonneg (-ScreenLists.hook)
  have c₂ := derivativeCost_nonneg ScreenLists.twist
  have c₃ := coeffCost_nonneg (-ScreenLists.hook)
  have c₄ := coeffCost_nonneg ScreenLists.twist
  have c₅ := coeffCost_nonneg ScreenLists.turnBack
  have c₆ := (Planar.componentCost_pos hK₀ 0 3).le
  have c₇ := (Planar.componentCost_pos hK₀ 0 1).le
  have c₈ := zero_le_one.trans (Planar.Bands.comparisonCost_ge_one p hK 3)
  have c₉ := ScreenEnergy.productFactor_nonneg hK₀ 0 2 0 1 (norm_nonneg ScreenLists.slot)
  have c₀ := ScreenEnergy.productFactor_nonneg hK₀ 0 1 0 2 (norm_nonneg ScreenLists.tensor)
  unfold sourceConstant
  positivity

/-! ### Positive time -/

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) {m : ℕ} {v : planeAt θ}

theorem cutShear_smooth (m : ℕ) (v : planeAt θ) : Smooth S (D.cutShear σ θ c x₀ m v) := by
  intro i j
  have hf := FaceSetting.planeField_smooth (D.chart σ θ) c
    (FaceSetting.tensor_smooth (shear_tensor D.T σ θ ((Angular.identifyPlane θ).symm v))) i j
  have hϑ := ((D.graph_cutoffs_face σ θ c x₀).smooth m).comp (contDiff_snd (E := ℝ) (F := R₂))
  refine (hϑ.contDiffOn.smul hf).congr fun z _ => ?_
  exact congrFun (map_smul (Tensor.components Sharp.Frame.basis 0 2) _ _) (i,j)

/-- The cut list is square integrable on every slice. -/
theorem cutList_two (m : ℕ) (v : planeAt θ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    MemLp (fun y => D.cutList σ θ c x₀ m v (t,y)) 2 volume :=
  slice_memLp D.T.pos (D.cutList_smooth σ θ c x₀ m v)
    ((D.graph_cutoffs_face σ θ c x₀).compact m)
    (fun _ hz => D.cutList_support σ θ c x₀ m v hz) ht

variable (hv : ‖v‖ = 1) (hm : m ≤ 3)
include hv hm

/-- Step 1: the block norm of the initial slice. -/
theorem start_bound (C : Cutoff) : fixedRealFourier C (slice volume (D.cutList σ θ c x₀ m v) 0) ≤
    ENNReal.ofReal (startCost K Λ) * ENNReal.ofReal (K*η) := by
  obtain ⟨hG,h₁,h₂,h₃⟩ := D.cutoff_bounds σ θ c x₀ m hm
  have ha : faceHalf (D.planar σ θ c) (D.toBackground.shear σ θ v) ≤ ENNReal.ofReal (K*η) :=
    (le_add_self.trans le_self_add).trans (D.angular σ θ c v hv)
  obtain ⟨h,hb⟩ := cut_leaf C (D.planar σ θ c).A.initialLeaf (ha.trans_lt ENNReal.ofReal_lt_top)
    ((D.graph_cutoffs_face σ θ c x₀).smooth m) hG h₁ h₂ h₃
  have he : slice volume (D.cutList σ θ c x₀ m v) 0 = h.toLp _ := slice_eq h
  rw [he]
  exact hb.trans (mul_le_mul_right ha _)

/-- Steps 2 and 3: the block norm of the cut shear on the slab. -/
theorem cutList_blocks (C : Cutoff) : realFourier C ⊤ S (D.cutList σ θ c x₀ m v) ≤
    ENNReal.ofReal (shearCost p K Λ * η) := by
  obtain ⟨P,G,H⟩ := D.splitting σ θ c
  obtain ⟨P',-,hP⟩ := H.rate
  have hK : 0 < K := zero_lt_one.trans_le D.one
  have hS : S ∈ Ioc (0:ℝ) 1 := ⟨D.T.pos,D.time⟩
  have hu := D.cutList_smooth σ θ c x₀ m v
  have hO : IsCompact (tsupport (D.cutoff σ θ c x₀ m)) :=
    (D.graph_cutoffs_face σ θ c x₀).compact m
  have h₀ (z : ℝ × R₂) (hz : z.2 ∉ tsupport (D.cutoff σ θ c x₀ m)) :
      D.cutList σ θ c x₀ m v z = 0 := D.cutList_support σ θ c x₀ m v hz
  have hk := matrixConstant_nonneg hK
  have hb := absorb_matrix hS hu (D.cutList_equation σ θ c x₀ m v H hP)
    (D.source_estimate σ θ c x₀ hv hm C H hP)
    (strip_measurable (D.matrixList_smooth σ θ c).continuousOn) hk
    ((D.matrix_bound σ θ c).trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hk D.range.2)))
    (D.cutList_two σ θ c x₀ m v 0 (left_mem_Icc.mpr hS.1.le)) (slab_memLp hS hu hO h₀)
    (blocks_finite C hS.1 hu hO h₀)
  have hG := (D.cutoff_bounds σ θ c x₀ m hm).1
  have c₁ := startCost_nonneg hK hG
  have c₂ := sourceConstant_nonneg p D.one (D.normalConstant_nonneg σ θ c x₀)
  have c₃ := pieceCost_nonneg (mul_nonneg (coeffCost_nonneg ScreenLists.act) hk)
    (pieces (coeffCost ScreenLists.act * matrixConstant K))
  have hη := D.range.1
  refine (hb.trans (mul_le_mul_right (add_le_add_left (D.start_bound σ θ c x₀ hv hm C) _) _)
    ).trans_eq ?_
  rw [← ENNReal.ofReal_mul c₁,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul c₃,shearCost,actionSize]
  congr 1
  ring

/-- The planar block norm and the Besov norm on every leaf. -/
theorem cutShear_bounds (C : Cutoff) :
    Pq p ⊤ ((D.planar σ θ c).A.toSlab (D.planar σ θ c).coordinates.density)
      (D.cutShear σ θ c x₀ m v) ≤
        ENNReal.ofReal (comparisonCost K (0+2) p * (shearCost p K Λ * η)) ∧
    ∀ (t : ℝ) (ht : t ∈ Icc 0 S), leafBesov p ((D.planar σ θ c).A.leaf t ht)
      (fun y => D.cutShear σ θ c x₀ m v (t,y)) ≤
        ENNReal.ofReal (comparisonCost K (0+2) p * (shearCost p K Λ * η)) := by
  have hb := D.cutList_blocks σ θ c x₀ hv hm C
  have h₁ := zero_lt_one.trans_le (Planar.Bands.comparisonCost_ge_one p D.one (0+2))
  have h₂ := D.cutList_two σ θ c x₀ m v
  rw [ENNReal.ofReal_mul h₁.le]
  constructor
  · have hF : Planar.Bands.MeasurableField S (D.cutShear σ θ c x₀ m v) :=
      Planar.Bands.measurableField_of_slab fun i j => (strip_measurable
        (D.cutShear_smooth σ θ c x₀ m v i j).continuousOn).aemeasurable.nullMeasurable
    have ha : Planar.Bands.Admissible ((D.planar σ θ c).A.toSlab
        (D.planar σ θ c).coordinates.density) (D.cutShear σ θ c x₀ m v) :=
      (Planar.Bands.admissible_iff _).mpr ((ae_restrict_mem measurableSet_Icc).mono h₂)
    have h := (Planar.Besov.mixed p C (D.planar σ θ c).A (D.planar σ θ c).coordinates.density
      (q := ⊤) le_top hF ha).1
    exact ((ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr h₁).ne' ENNReal.ofReal_ne_top).mp
      h).trans (mul_le_mul_right hb _)
  · intro t ht
    refine (leafBesov_le C p ((D.planar σ θ c).A.leaf t ht)
      ((D.planar σ θ c).coordinates.density t ht) (h₂ t ht)).trans (mul_le_mul_right ?_ _)
    exact (slice_blocks_le C D.T.pos (D.cutList_smooth σ θ c x₀ m v).continuousOn
      ((D.graph_cutoffs_face σ θ c x₀).compact m)
      (fun _ hz => D.cutList_support σ θ c x₀ m v hz) h₂ ht).trans hb

end SlabData

/-! ### The single slice -/

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (x₀ : Space) {m : ℕ} {v : planeAt θ}

/-- The cut field `ϑ_mC_v` on the initial section. -/
def cutShear (m : ℕ) (v : planeAt θ) (y : R₂) : Tensor R₂ 0 2 :=
  D.cutoff σ θ c x₀ m y • capPlane (D.graph σ θ) c (D.toCapBackground.shear σ θ v) y

/-- The size of the cutoffs with index at most 3. -/
theorem cutoff_bounds (hm : m ≤ 3) : 0 ≤ graphConstant K Λ ∧
    (∀ y, |D.cutoff σ θ c x₀ m y| ≤ 1) ∧
    (∀ y, ‖fderiv ℝ (D.cutoff σ θ c x₀ m) y‖ ≤ graphConstant K Λ) ∧
    volume (tsupport (D.cutoff σ θ c x₀ m)) ≤ ENNReal.ofReal (graphConstant K Λ) := by
  have H := ((D.initial_face σ θ c).2.2.2 x₀).1
  have h := H.derivatives m hm
  refine ⟨(by positivity : (0:ℝ) ≤ _).trans (h 0),fun y => abs_le.mpr
    ⟨by linarith [(H.range m y).1],(H.range m y).2⟩,fun y => ?_,H.area m hm⟩
  have := h y
  linarith [abs_nonneg (D.cutoff σ θ c x₀ m y),
    norm_nonneg (fderiv ℝ (fderiv ℝ (D.cutoff σ θ c x₀ m)) y)]

/-- Step 1 for `S = 0`: the block norm and the Besov norm of the single slice. -/
theorem cutShear_bounds (C : Cutoff) (p : Heat.Profiles) (hv : ‖v‖ = 1) (hm : m ≤ 3) :
    ∃ h : MemLp ((D.leaf σ θ c).list (D.cutShear σ θ c x₀ m v)) 2 volume,
      fixedRealFourier C (h.toLp ((D.leaf σ θ c).list (D.cutShear σ θ c x₀ m v))) ≤
        ENNReal.ofReal (startCost K Λ * (K*η)) ∧
      leafBesov p (D.leaf σ θ c) (D.cutShear σ θ c x₀ m v) ≤
        ENNReal.ofReal (comparisonCost K (0+2) p * (startCost K Λ * (K*η))) := by
  obtain ⟨hG,h₁,h₂,h₃⟩ := D.cutoff_bounds σ θ c x₀ hm
  have ha : Planar.fractional (D.leaf σ θ c) (1/2)
      (capPlane (D.graph σ θ) c (D.toCapBackground.shear σ θ v)) ≤ ENNReal.ofReal (K*η) :=
    (le_add_self.trans le_self_add).trans (D.angular σ θ c v hv)
  obtain ⟨h,hb⟩ := cut_leaf C (D.leaf σ θ c) (ha.trans_lt ENNReal.ofReal_lt_top)
    (((D.initial_face σ θ c).2.2.2 x₀).1.smooth m) hG h₁ h₂ h₃
  have hc := (hb.trans (mul_le_mul_right ha _)).trans_eq (ENNReal.ofReal_mul
    (startCost_nonneg (zero_lt_one.trans_le D.one) hG)).symm
  refine ⟨h,hc,?_⟩
  rw [ENNReal.ofReal_mul (zero_le_one.trans (Planar.Bands.comparisonCost_ge_one p D.one (0+2)))]
  exact (leafBesov_le C p (D.leaf σ θ c) (D.leaf_bounds σ θ c).density h).trans
    (mul_le_mul_right hc _)

end CapData

/-- **Lemma** `st:fd115-3:shear`, the localized angular shear bound. The constant M only depends on
the cutoff of the blocks, the heat profiles, K and Λ. For `S > 0` the block norm `𝒳_∞` of the
component list, the planar norm `𝓑⁰ = 𝒫_∞` and the Besov norm on the leaf at every time are at most
`Mη`. For `S = 0` these are the block norm and the Besov norm of the single slice. The norm
`leafBesov` is infinite for fields which are not square integrable on the leaf. -/
theorem localized_shear (C : Cutoff) (p : Heat.Profiles) (K Λ : ℝ) : ∃ M : ℝ, 0 < M ∧
    (∀ {S η : ℝ} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ) (x₀ : Space)
      (v : planeAt θ), ‖v‖ = 1 → ∀ m ≤ 3,
        let Q := D.planar σ θ c
        realFourier C ⊤ S (Q.A.entries (D.cutShear σ θ c x₀ m v)) ≤ ENNReal.ofReal (M*η) ∧
        Pq p ⊤ (Q.A.toSlab Q.coordinates.density) (D.cutShear σ θ c x₀ m v) ≤
          ENNReal.ofReal (M*η) ∧
        ∀ (t : ℝ) (ht : t ∈ Icc 0 S), leafBesov p (Q.A.leaf t ht)
          (fun y => D.cutShear σ θ c x₀ m v (t,y)) ≤ ENNReal.ofReal (M*η)) ∧
    ∀ {η : ℝ} (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (x₀ : Space)
      (v : planeAt θ), ‖v‖ = 1 → ∀ m ≤ 3,
        ∃ h : MemLp ((D.leaf σ θ c).list (D.cutShear σ θ c x₀ m v)) 2 volume,
          fixedRealFourier C (h.toLp ((D.leaf σ θ c).list (D.cutShear σ θ c x₀ m v))) ≤
            ENNReal.ofReal (M*η) ∧
          leafBesov p (D.leaf σ θ c) (D.cutShear σ θ c x₀ m v) ≤ ENNReal.ofReal (M*η) := by
  let q := comparisonCost K (0+2) p
  let M := max 1 (max (max (shearCost p K Λ) (q * shearCost p K Λ))
    (max (startCost K Λ * K) (q * (startCost K Λ * K))))
  have h₁ : shearCost p K Λ ≤ M :=
    le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have h₂ : q * shearCost p K Λ ≤ M :=
    le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have h₃ : startCost K Λ * K ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₄ : q * (startCost K Λ * K) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hle {a η : ℝ} (h : a ≤ M) (hη : 0 ≤ η) : ENNReal.ofReal (a*η) ≤ ENNReal.ofReal (M*η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hη)
  refine ⟨M,zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro S η D σ θ c x₀ v hv m hm
    obtain ⟨b₁,b₂⟩ := D.cutShear_bounds σ θ c x₀ hv hm C
    rw [← mul_assoc] at b₁ b₂
    exact ⟨(D.cutList_blocks σ θ c x₀ hv hm C).trans (hle h₁ D.range.1),
      b₁.trans (hle h₂ D.range.1),fun t ht => (b₂ t ht).trans (hle h₂ D.range.1)⟩
  · intro η D σ θ c x₀ v hv m hm
    obtain ⟨h,b₁,b₂⟩ := D.cutShear_bounds σ θ c x₀ C p hv hm
    rw [← mul_assoc] at b₁
    rw [← mul_assoc (startCost K Λ),← mul_assoc] at b₂
    exact ⟨h,b₁.trans (hle h₃ D.range.1),b₂.trans (hle h₄ D.range.1)⟩

end Curvature.Optical.Alignment
