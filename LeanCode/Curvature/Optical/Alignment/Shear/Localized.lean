import Curvature.Optical.Alignment.Shear.CutLists
import Curvature.Optical.Alignment.Shear.Matrix
import Curvature.Optical.Alignment.ShearEquation

/-!
# The localized shear bound on a slab

Steps 2 and 3 of Lemma `st:fd115-3:shear` for `S > 0`. The equation of the differentiated shear is
multiplied by a cutoff `ϑ_m` which does not depend on time. Every source is a fixed contraction of
the list of `ϑ_mW` or `nϑ_mW` with the time derivative of a primitive or with a bulk field, and the
matrix term is absorbed on short prefixes.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant)
open Bootstrap.Integrated (term derivativeCost coeffCost)
open Bootstrap.Joint (Estimate)
open Fourier.ProductL2 (slice slice_of_ae)
open Hodge (WeakTime)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open PlanarTransport
open Planar.Bands (comparisonCost fixedRealFourier realFourier)
open Sharp (Cutoff openSlab slab)
open Sharp.Euclidean (energy M)
open Sharp.Frame (ListSpace SlabField Word)
open Sobolev (HasWeakDeriv)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {Λ S K η : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

namespace ScreenLists

/-- The contraction of the list of `κ̄⊗χ` in the equation. -/
def turnBack : ListSpace 1 →L[ℝ] ListSpace 3 →L[ℝ] ListSpace 2 := -((2:ℝ) • hook) - bend

/-- The multiple of the right side by a number, as a sum of fixed contractions of the lists of
`ϑW`, `nϑW` and of the matrix `n(χ + ½dγ)` acting on `ϑC_v`. -/
theorem cut_rate (ϑ n : ℝ) (d : ListSpace 0) (w z k z' : ListSpace 1) (χ C : ListSpace 2)
    (P' G : ListSpace 3) : ϑ • shearRate n (d default) w z k z' χ C P' G =
      (((((-hook) (ϑ • w) P' + twist (ϑ • w) z') + (-hook) (ϑ • w) G) +
        twist (n • (ϑ • w)) (slot χ z)) + twist (n • (ϑ • w)) (slot χ k)) +
          turnBack (n • (ϑ • w)) (tensor k χ) + act (n • (χ + halfMetric d)) (ϑ • C) := by
  have h : turnBack (n • (ϑ • w)) (tensor k χ) =
      -((2:ℝ) • hook (n • (ϑ • w)) (tensor k χ)) - bend (n • (ϑ • w)) (tensor k χ) := rfl
  have h' (P : ListSpace 3) : (-hook) (ϑ • w) P = -hook (ϑ • w) P := rfl
  rw [shearRate_eq,act_matrix,h,h',h']
  simp only [map_smul,map_add,smul_apply]
  module

end ScreenLists

open ScreenLists

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) (m : ℕ) (v : planeAt θ)

/-- The cut field `ϑ_mC_v` on the face. -/
def cutShear : SlabField 0 2 := fun z =>
  D.cutoff σ θ c x₀ m z.2 • (D.chart σ θ).planeField c (D.toBackground.shear σ θ v) z

/-- The list of the cut field. -/
def cutList : ℝ × R₂ → ListSpace (0+2) := (D.planar σ θ c).A.entries (D.cutShear σ θ c x₀ m v)

theorem cutList_eq (z : ℝ × R₂) : D.cutList σ θ c x₀ m v z = D.cutoff σ θ c x₀ m z.2 •
    (D.planar σ θ c).list (D.toBackground.shear σ θ v) z :=
  map_smul (Sharp.Frame.components ((D.planar σ θ c).A.e z.1 z.2) 0 2) _ _

theorem cutList_smooth : ContDiffOn ℝ ∞ (D.cutList σ θ c x₀ m v) 𝓧 := by
  have hf := (D.planar σ θ c).list_smooth
    (shear_tensor D.T σ θ ((Angular.identifyPlane θ).symm v))
  have hϑ := ((D.graph_cutoffs_face σ θ c x₀).smooth m).comp (contDiff_snd (E := ℝ) (F := R₂))
  exact (hϑ.contDiffOn.smul hf).congr fun z _ => D.cutList_eq σ θ c x₀ m v z

theorem cutList_support {z : ℝ × R₂} (hz : z.2 ∉ tsupport (D.cutoff σ θ c x₀ m)) :
    D.cutList σ θ c x₀ m v z = 0 := by
  rw [cutList_eq,image_eq_zero_of_notMem_tsupport hz,zero_smul]

/-- The sources of the equation of the cut list. -/
def cutSource (P' G : ℝ × R₂ → ListSpace (0+3)) : ℝ × R₂ → ListSpace 2 :=
  let a := D.normalList σ θ c x₀ m v
  let b := D.lapsedList σ θ c x₀ m v
  let Q := D.planar σ θ c
  ((((term (-hook) a P' + term twist a
    (Q.A.entries (Q.A.Dt ((D.chart σ θ).planeField c (zetaField D.T σ θ))))) + term (-hook) a G) +
      term twist b fun z => slot (Q.list (chiField D.T σ θ) z) (Q.list (zetaField D.T σ θ) z)) +
        term twist b fun z => slot (Q.list (chiField D.T σ θ) z)
          (Q.list (kappaBarField D.T σ θ) z)) +
            term turnBack b fun z => tensor (Q.list (kappaBarField D.T σ θ) z)
              (Q.list (chiField D.T σ θ) z)

/-- The equation of the cut list with its matrix term. -/
theorem cutList_equation {M : ℝ} {P G : SlabField 0 3}
    (H : (D.planar σ θ c).Splitting p (chiField D.T σ θ) M P G) {P' : ℝ × R₂ → ListSpace (0+3)}
    (hP : HasWeakDeriv volume (openSlab S) [(1,0)] ((D.planar σ θ c).A.entries P) P') :
    WeakTime S (D.cutList σ θ c x₀ m v) (D.cutSource σ θ c x₀ m v P'
      ((D.planar σ θ c).A.entries G) + term ScreenLists.act
        (D.matrixList σ θ c) (D.cutList σ θ c x₀ m v)) := by
  have hϑ : ContDiffOn ℝ ∞ (fun z : ℝ × R₂ => D.cutoff σ θ c x₀ m z.2) (openSlab S) :=
    (((D.graph_cutoffs_face σ θ c x₀).smooth m).comp contDiff_snd).contDiffOn
  have h := ((shear_equation D σ θ c H).2 v P' hP).mul_cutoff hϑ
  refine h.congr (.of_forall fun z => (D.cutList_eq σ θ c x₀ m v z).symm) (.of_forall fun z => ?_)
  have h₀ : fderiv ℝ (fun z : ℝ × R₂ => D.cutoff σ θ c x₀ m z.2) z (1,0) = 0 := by
    have hd : DifferentiableAt ℝ (D.cutoff σ θ c x₀ m) z.2 :=
      ((D.graph_cutoffs_face σ θ c x₀).smooth m).differentiable (by simp) z.2
    have := (hd.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).fderiv
    refine (DFunLike.congr_fun this (1,0)).trans ?_
    exact (fderiv ℝ (D.cutoff σ θ c x₀ m) z.2).map_zero
  have h₁ : ((D.planar σ θ c).list (defectField D.T σ θ) z : ListSpace 0) default =
      ((D.T.phase σ).jet ((D.chart σ θ).face c z) θ).d := (D.planar σ θ c).list_defect z
  have h₂ := cut_rate (D.cutoff σ θ c x₀ m z.2) (D.T.slab.n ((D.chart σ θ).face c z))
    ((D.planar σ θ c).list (defectField D.T σ θ) z) ((D.planar σ θ c).list (D.flatW σ θ v) z)
    ((D.planar σ θ c).list (zetaField D.T σ θ) z) ((D.planar σ θ c).list (kappaBarField D.T σ θ) z)
    ((D.planar σ θ c).A.entries ((D.planar σ θ c).A.Dt
      ((D.chart σ θ).planeField c (zetaField D.T σ θ))) z)
    ((D.planar σ θ c).list (chiField D.T σ θ) z)
    ((D.planar σ θ c).list (D.toBackground.shear σ θ v) z) (P' z)
    ((D.planar σ θ c).A.entries G z)
  rw [h₁] at h₂
  refine (congrArg₂ (· + ·) h₂ ((congrArg (· • _) h₀).trans (zero_smul ℝ _))).trans
    ((add_zero _).trans ?_)
  have h₃ : D.cutoff σ θ c x₀ m z.2 • (D.planar σ θ c).list (D.flatW σ θ v) z =
    D.normalList σ θ c x₀ m v z := (D.normalList_eq σ θ c x₀ m v z).symm
  rw [h₃,← D.cutList_eq σ θ c x₀ m v z]
  rfl

end SlabData

/-! ### The bulk field of a splitting -/

namespace FaceSetting
variable {T : Dispersive.Rays.TransportedDatum S} {σ : Sign} {θ : Sphere} {F₀ : FaceChart T σ θ}
  {c : ℝ} {Q : FaceSetting F₀ c K} {p : Heat.Profiles} {k : ℕ} {F : SlotField k} {M : ℝ}
  {P G : SlabField 0 (k+1)}

/-- The list of the bulk field of a splitting is square integrable, with summable blocks. -/
theorem Splitting.error_list (H : Q.Splitting p F M P G) (C : Cutoff) :
    MemLp (Q.A.entries G) 2 (slab S) ∧ realFourier C 2 S (Q.A.entries G) ≤
      ENNReal.ofReal (comparisonCost K (0+(k+1)) p) * ENNReal.ofReal M := by
  have hG : Planar.Bands.Pq p 2 (Q.A.toSlab Q.coordinates.density) G ≤ ENNReal.ofReal M :=
    le_add_self.trans H.bound
  have ha : Planar.Bands.Admissible (Q.A.toSlab Q.coordinates.density) G := by
    by_contra h
    rw [(Planar.Bands.outside p 2 _ h).1] at hG
    exact ENNReal.ofReal_lt_top.not_ge hG
  have hF : Planar.Bands.MeasurableField S G := Planar.Bands.measurableField_of_slab
    fun i j => (H.borel_error (i,j)).nullMeasurable
  have hb := ((Planar.Besov.mixed p C Q.A Q.coordinates.density (q := 2) one_le_two hF ha).2).trans
    (mul_le_mul_right hG _)
  have hm : AEStronglyMeasurable (Q.A.entries G) (slab S) :=
    Q.A.entries_measurable fun I J => (H.borel_error (I,J)).aestronglyMeasurable
  refine ⟨⟨hm,?_⟩,hb⟩
  have hs := (Planar.Bands.admissible_iff _).mp ha
  have he : eLpNorm (Q.A.entries G) 2 (slab S) =
      eLpNorm (slice volume (Q.A.entries G)) 2 (Sharp.time S) := by
    rw [← Sharp.tx_two hm,Sharp.tx]
    refine eLpNorm_congr_enorm_ae ?_
    filter_upwards [hs] with t ht
    rw [enorm_eq_self,Lp.enorm_def]
    exact (eLpNorm_congr_ae (Fourier.ProductL2.coe_slice ht)).symm
  rw [he]
  exact ((Bootstrap.Blocks.both C hm).1.trans hb).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

end FaceSetting

/-! ### The estimate -/

/-- The cost of the six sources. -/
def sourceConstant (p : Heat.Profiles) (K Λ : ℝ) : ℝ :=
  ((((derivativeCost (-hook) * normalConstant K Λ * (Planar.componentCost K 0 3 * K) +
    derivativeCost twist * normalConstant K Λ * (Planar.componentCost K 0 1 * K)) +
      coeffCost (-hook) * normalConstant K Λ * (comparisonCost K 3 p * K)) +
        coeffCost twist * normalConstant K Λ * (ScreenEnergy.productFactor K 0 2 0 1 ‖slot‖ *
          (K*K))) + coeffCost twist * normalConstant K Λ *
            (ScreenEnergy.productFactor K 0 2 0 1 ‖slot‖ * (K*K))) +
              coeffCost turnBack * normalConstant K Λ *
                (ScreenEnergy.productFactor K 0 1 0 2 ‖tensor‖ * (K*K))

private theorem triple {x y : ℝ≥0∞} {a b c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hx : x ≤ ENNReal.ofReal a) (hy : y ≤ ENNReal.ofReal b) :
    ENNReal.ofReal c * x * y ≤ ENNReal.ofReal (c*a*b) := by
  rw [ENNReal.ofReal_mul (mul_nonneg hc ha),ENNReal.ofReal_mul hc]
  gcongr

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) {m : ℕ} {v : planeAt θ} (hv : ‖v‖ = 1) (hm : m ≤ 3)

include D σ θ c x₀ in
theorem normalConstant_nonneg : 0 ≤ normalConstant K Λ := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hG := (D.cutoff_bounds σ θ c x₀ 0 (Nat.zero_le 3)).1
  have hs : 0 ≤ normalSlope K Λ := mul_nonneg (entryCost_nonneg hK hG 1) (add_nonneg hK hK)
  unfold normalConstant
  positivity

include hv hm in
/-- The energy and the coefficient norms of the lists of `ϑ_mW` and `nϑ_mW`. -/
theorem normal_costs : energy S (D.normalList σ θ c x₀ m v) ≤ ENNReal.ofReal (normalConstant K Λ) ∧
    M S (D.normalList σ θ c x₀ m v) ≤ ENNReal.ofReal (normalConstant K Λ) ∧
    M S (D.lapsedList σ θ c x₀ m v) ≤ ENNReal.ofReal (normalConstant K Λ) := by
  obtain ⟨h₁,h₂,-,h⟩ := D.normal_coefficients σ θ c x₀ hv hm
  have e₁ := (le_self_add.trans le_self_add).trans h
  have e₂ := (le_self_add.trans le_add_self).trans h
  have e₃ := (le_add_self.trans le_add_self).trans h
  rw [add_assoc] at e₂ e₃
  have k₂ := le_add_self.trans e₂
  have k₃ := le_add_self.trans e₃
  refine ⟨e₁,?_,?_⟩
  · rwa [(classical_multiplier D.T.pos h₁ ((le_self_add.trans k₂).trans_lt
      ENNReal.ofReal_lt_top)).2]
  · rwa [(classical_multiplier D.T.pos h₂ ((le_self_add.trans k₃).trans_lt
      ENNReal.ofReal_lt_top)).2]

include hv hm in
/-- The sources of the cut equation cost a fixed multiple of η. -/
theorem source_estimate (C : Cutoff) {P G : SlabField 0 3}
    (H : (D.planar σ θ c).Splitting p (chiField D.T σ θ) (K*η) P G)
    {P' : ℝ × R₂ → ListSpace (0+3)}
    (hP : HasWeakDeriv volume (openSlab S) [(1,0)] ((D.planar σ θ c).A.entries P) P') :
    Estimate C S (D.cutSource σ θ c x₀ m v P' ((D.planar σ θ c).A.entries G))
      (ENNReal.ofReal (sourceConstant p K Λ * η)) := by
  have hK : 0 < K := zero_lt_one.trans_le D.one
  have hη := D.range.1
  have hx : 0 ≤ K*η := mul_nonneg hK.le hη
  have hN := D.normalConstant_nonneg σ θ c x₀
  obtain ⟨n₁,n₂,n₃⟩ := D.normal_costs σ θ c x₀ hv hm
  obtain ⟨e₁,e₂,e₃,-⟩ := D.rows σ θ c
  have e₄ := le_add_self.trans e₃
  have ma := strip_measurable (D.normalList_smooth σ θ c x₀ m v).continuousOn
  have mb := strip_measurable (D.lapsedList_smooth σ θ c x₀ m v).continuousOn
  have hlt {x : ℝ≥0∞} {a : ℝ} (h : x ≤ ENNReal.ofReal a) : x < ⊤ :=
    h.trans_lt ENNReal.ofReal_lt_top
  -- the two time derivatives
  have hE {a b : ℕ} {F : SlabField a b} (h : (D.planar σ θ c).A.energy F ≤ ENNReal.ofReal (K*η)) :
      energy S ((D.planar σ θ c).A.entries F) ≤
        ENNReal.ofReal (Planar.componentCost K a b * (K*η)) := by
    rw [ENNReal.ofReal_mul (Planar.componentCost_pos hK a b).le]
    exact ((D.planar σ θ c).A.component_energy F).trans (mul_le_mul_right h _)
  have p₁ := hE (le_self_add.trans H.bound)
  have p₂ := hE (F := (D.chart σ θ).planeField c (zetaField D.T σ θ)) e₂
  have t₁ := (derivative_estimate (C := C) (-hook) D.T.pos (hlt n₁) (hlt p₁) hP).mono
    (triple (derivativeCost_nonneg _) hN n₁ p₁)
  have t₂ := (derivative_estimate (C := C) twist D.T.pos (hlt n₁) (hlt p₂)
    ((D.planar σ θ c).A.weak_time_entries ((D.planar σ θ c).A.weakTime_classical
      (FaceSetting.planeField_smooth (D.chart σ θ) c
        (FaceSetting.tensor_smooth (zeta_tensor D.T σ θ)))))).mono
        (triple (derivativeCost_nonneg _) hN n₁ p₂)
  -- the bulk field of the splitting
  obtain ⟨g₁,g₂⟩ := H.error_list C
  rw [← ENNReal.ofReal_mul (zero_le_one.trans (Planar.Bands.comparisonCost_ge_one p D.one _))] at g₂
  have t₃ := (coefficient_estimate (C := C) (-hook) D.T.pos ma (hlt n₂) g₁ (hlt g₂)).mono
    (triple (coeffCost_nonneg _) hN n₂ g₂)
  -- the three quadratic fields
  have hQ {a b a' b' : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (B : ListSpace (a+b) →L[ℝ] ListSpace (a'+b') →L[ℝ] E)
      {F : SlabField a b} {F' : SlabField a' b'}
      (h : (D.planar σ θ c).A.energy F ≤ ENNReal.ofReal (K*η))
      (h' : (D.planar σ θ c).A.energy F' ≤ ENNReal.ofReal (K*η)) :
      MemLp (fun z => B ((D.planar σ θ c).A.entries F z) ((D.planar σ θ c).A.entries F' z)) 2
        (slab S) ∧ realFourier C 2 S (fun z => B ((D.planar σ θ c).A.entries F z)
          ((D.planar σ θ c).A.entries F' z)) ≤
            ENNReal.ofReal (ScreenEnergy.productFactor K a b a' b' ‖B‖ * (K*K) * η) := by
    obtain ⟨h₁,h₂⟩ := ScreenEnergy.slab_products C (D.planar σ θ c).A B (hlt h) (hlt h')
    have hf := ScreenEnergy.productFactor_nonneg hK a b a' b' (norm_nonneg B)
    refine ⟨h₁,h₂.trans ((triple hf hx h h').trans (ENNReal.ofReal_le_ofReal ?_))⟩
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hη D.range.2 : η*η ≤ η)
      (by positivity : 0 ≤ ScreenEnergy.productFactor K a b a' b' ‖B‖ * (K*K))
    linarith
  have q₁ := hQ slot (F := (D.chart σ θ).planeField c (chiField D.T σ θ))
    (F' := (D.chart σ θ).planeField c (zetaField D.T σ θ)) e₁ e₂
  have q₂ := hQ slot (F := (D.chart σ θ).planeField c (chiField D.T σ θ))
    (F' := (D.chart σ θ).planeField c (kappaBarField D.T σ θ)) e₁ e₄
  have q₃ := hQ tensor (F := (D.chart σ θ).planeField c (kappaBarField D.T σ θ))
    (F' := (D.chart σ θ).planeField c (chiField D.T σ θ)) e₄ e₁
  have t₄ := (coefficient_estimate (C := C) twist D.T.pos mb (hlt n₃) q₁.1 (hlt q₁.2)).mono
    (triple (coeffCost_nonneg _) hN n₃ q₁.2)
  have t₅ := (coefficient_estimate (C := C) twist D.T.pos mb (hlt n₃) q₂.1 (hlt q₂.2)).mono
    (triple (coeffCost_nonneg _) hN n₃ q₂.2)
  have t₆ := (coefficient_estimate (C := C) turnBack D.T.pos mb (hlt n₃) q₃.1 (hlt q₃.2)).mono
    (triple (coeffCost_nonneg _) hN n₃ q₃.2)
  refine (((((t₁.add t₂).add t₃).add t₄).add t₅).add t₆).mono (le_of_eq ?_)
  have c₁ := derivativeCost_nonneg (-hook)
  have c₂ := derivativeCost_nonneg twist
  have c₃ := coeffCost_nonneg (-hook)
  have c₄ := coeffCost_nonneg twist
  have c₅ := coeffCost_nonneg turnBack
  have c₆ := (Planar.componentCost_pos hK 0 (2+1)).le
  have c₇ := (Planar.componentCost_pos hK 0 1).le
  have c₈ := zero_le_one.trans (Planar.Bands.comparisonCost_ge_one p D.one (0+(2+1)))
  have c₉ := ScreenEnergy.productFactor_nonneg hK 0 2 0 1 (norm_nonneg slot)
  have c₀ := ScreenEnergy.productFactor_nonneg hK 0 1 0 2 (norm_nonneg tensor)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),sourceConstant]
  congr 1
  ring

end SlabData

end Curvature.Optical.Alignment
