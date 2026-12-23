import Curvature.Optical.Alignment.Gradients.Constants
import Curvature.Optical.Alignment.Gradients.SlabRow
import Curvature.Optical.Alignment.ShearBound

/-!
# The localized component gradients on a slab

Lemma `st:fd115-3:gradients` for `S > 0`. The coefficients `W♭`, `(ΠE_i)♭`, `w_l` and `N^i` are
bounded and their section derivatives are bounded in `L²(dy)` at every time, by the traces of the
connection arrays and of `χ`, `k_P`. The cut coefficients are therefore multipliers of the block
norm, and the remaining lists have block norm at most `Cη`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Planar.Bands (Pq comparisonCost realFourier)
open ScreenEnergy (slab_traces traceFactor traceFactor_pos)
open Sharp (Cutoff)
open Sharp.Frame (ListSpace SlabField Smooth Word)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {Λ S K η : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-! ### Fields of finite energy -/

/-- The list of a field of finite energy has a block bound, and for a smooth field every slice is
bounded in `L²(dy)`. -/
theorem energy_blocks (C : Cutoff) (A : Planar.Geometry K S) {p q : ℕ} {F : SlabField p q} {M : ℝ}
    (hF : A.energy F ≤ ENNReal.ofReal M) :
    BlockBound C S (A.entries F) (ENNReal.ofReal (traceFactor K p q) * ENNReal.ofReal M) ∧
    (Smooth S F → ∀ t ∈ Icc 0 S, eLpNorm (fun y => A.entries F (t,y)) 2 volume ≤
      ENNReal.ofReal (traceFactor K p q) * ENNReal.ofReal M) := by
  obtain ⟨U,-,h₁,h₂,h₃⟩ := slab_traces C A (hF.trans_lt ENNReal.ofReal_lt_top)
  have h₄ := h₃.trans (mul_le_mul_right hF _)
  refine ⟨⟨?_,(le_add_self.trans le_self_add).trans h₄⟩,fun hs t ht => ?_⟩
  · filter_upwards [h₁] with t h
    exact (Lp.memLp _).ae_eq h
  · refine le_trans (le_of_eq (eLpNorm_congr_ae (h₂ hs t ht)).symm) ?_
    rw [← Lp.enorm_def]
    refine (enorm_le_half _).trans ?_
    rw [Sharp.Euclidean.realSize_physical]
    exact (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => ‖U t‖ₑ) t ht).trans
      ((le_self_add.trans le_self_add).trans h₄)

/-! ### Functions along a section -/

section Scalars
variable {T : Dispersive.Rays.TransportedDatum S} {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ)
  (c : ℝ) {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S))
include hf

theorem section_smooth : ContDiffOn ℝ ∞ (f ∘ C.face c) 𝓧 :=
  hf.comp (face_smooth C c) fun _ hz => ⟨hz.1,mem_univ _⟩

/-- The derivative of a function along a section is its section differential `d_Pf`. -/
theorem section_derivative {z : ℝ × R₂} (hz : z ∈ 𝓧) (w : R₂) :
    fderivWithin ℝ (f ∘ C.face c) 𝓧 z (0,w) =
      (T.phase σ).gradP θ f (C.face c z) (FaceSetting.lift C c z w) := by
  have hA := face_along C c hz
  have hd : DifferentiableWithinAt ℝ f (Slab.side (Icc (0:ℝ) S) Space) (C.face c z) :=
    (hf _ ⟨hz.1,mem_univ _⟩).differentiableWithinAt (by simp)
  have hq : MapsTo (C.face c) 𝓧 (Slab.side (Icc (0:ℝ) S) Space) :=
    fun y hy => ⟨hy.1,mem_univ _⟩
  rw [fderivWithin_comp z hd hA.df hq (hA.src z hz),ContinuousLinearMap.comp_apply,
    face_tangent_space C c hz]
  change _ = fderivWithin ℝ f (Slab.side (Icc (0:ℝ) S) Space) (C.face c z)
    ((T.phase σ).proj (C.face c z) θ (FaceSetting.lift C c z w))
  rw [lift_proj C c hz.1]

theorem section_gradient {z : ℝ × R₂} (hz : z ∈ 𝓧) (w : R₂) :
    fderiv ℝ (fun y => f (C.face c (z.1,y))) z.2 w =
      (T.phase σ).gradP θ f (C.face c z) (FaceSetting.lift C c z w) :=
  (MassiveShear.Face.fderiv_section (S := S) hz.1 (y := z.2)
    ((section_smooth C c hf z hz).differentiableWithinAt (by simp)) w).2.symm.trans
      (section_derivative C c hf hz w)

/-- The section differential of a smooth function is a smooth field on the face. -/
theorem planeGradient_smooth : Smooth S (C.planeField c fun p =>
    one ((T.phase σ).gradP θ f p)) := fun I J => by
  have h : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (f ∘ C.face c) 𝓧 z
      (0,Sharp.Frame.basis (J 0))) 𝓧 :=
    ((section_smooth C c hf).fderivWithin (slab_unique T.pos) (m := ∞) (by simp)).clm_apply
      contDiffOn_const
  refine h.congr fun z hz => ?_
  rw [FaceSetting.planeField_eq,LinearEquiv.apply_symm_apply,section_derivative C c hf hz]
  rfl

end Scalars

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) {m : ℕ} {v : planeAt θ} {t : ℝ}

include D in
theorem traceFactor_nonneg : 0 ≤ traceFactor K 0 2 :=
  (traceFactor_pos (zero_lt_one.trans_le D.one) 0 2).le

/-! ### The slices of the derivatives -/

theorem array_continuous (ht : t ∈ Icc 0 S) : Continuous fun y : R₂ =>
    √(∑ I, D.toBackground.array ((D.chart σ θ).face c (t,y)) I ^ 2) :=
  (continuous_finsetSum _ fun I _ => (D.section_continuous σ θ c
    (D.conn_smooth I.1.succ I.2.1.succ I.2.2.succ).continuousOn ht).pow 2).sqrt

/-- The connection array on a section in `L²(dy)`. -/
theorem array_slice (ht : t ∈ Icc 0 S) : eLpNorm (fun y : R₂ =>
    √(∑ I, D.toBackground.array ((D.chart σ θ).face c (t,y)) I ^ 2)) 2 volume ≤
      ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K*η)) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  obtain ⟨hF,-,h⟩ := D.slab_trace (σ := σ) (θ := θ) (c := c) (U := spatialArray D.toFields)
    (fun I => D.conn_smooth I.1.succ I.2.1.succ I.2.2.succ) ENNReal.ofReal_lt_top ht
    (D.spatial t ht)
  rw [ENNReal.ofReal_mul (traceCost_nonneg _ (by positivity))]
  refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun y => ?_))) h
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

/-- A field bounded by the connection array and the second form of the sections. -/
theorem turn_slice (C : Cutoff) {r : ℕ} {F : SlotField r}
    (hF : ∀ z : ℝ × R₂, z.1 ∈ Icc 0 S →
      frameLength ((D.planar σ θ c).screen z) (F ((D.chart σ θ).face c z)) ≤
        √(∑ I, D.toBackground.array ((D.chart σ θ).face c z) I ^ 2) +
          (frameLength ((D.planar σ θ c).screen z) (chiField D.T σ θ ((D.chart σ θ).face c z)) +
            frameLength ((D.planar σ θ c).screen z)
              (secondField D.T σ θ ((D.chart σ θ).face c z)))) (ht : t ∈ Icc 0 S) :
    eLpNorm (fun y => (D.planar σ θ c).A.magnitude ((D.chart σ θ).planeField c F) (t,y)) 2
      volume ≤ ENNReal.ofReal (turnConstant K (traceFactor K 0 2)) := by
  let Q := D.planar σ θ c
  have hK₀ : 0 < K := zero_lt_one.trans_le D.one
  obtain ⟨r₁,-,-,r₄,-⟩ := D.rows σ θ c
  have hη := D.range
  have hs (G : SlotField 2) (hG : (D.T.phase σ).ScreenTensor θ G)
      (hE : faceE Q G ≤ ENNReal.ofReal (K*η)) :
      Continuous (fun y => ‖Q.list G (t,y)‖) ∧ eLpNorm (fun y => ‖Q.list G (t,y)‖) 2 volume ≤
        ENNReal.ofReal (traceFactor K 0 2 * K) := by
    refine ⟨(slice_smooth (Q.list_smooth hG) ht).continuous.norm,?_⟩
    rw [eLpNorm_norm]
    refine ((energy_blocks C Q.A hE).2 (FaceSetting.planeField_smooth (D.chart σ θ) c
      (FaceSetting.tensor_smooth hG)) t ht).trans ?_
    rw [← ENNReal.ofReal_mul (traceFactor_pos hK₀ 0 2).le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hK₀.le hη.2) (traceFactor_pos hK₀ 0 2).le)
  obtain ⟨c₁,b₁⟩ := hs _ (chi_tensor D.T σ θ) r₁
  obtain ⟨c₂,b₂⟩ := hs _ (second_tensor D.T σ θ) r₄
  have c₀ := D.array_continuous σ θ c ht
  have b₀ : eLpNorm (fun y : R₂ => √(∑ I, D.toBackground.array ((D.chart σ θ).face c (t,y)) I
      ^ 2)) 2 volume ≤ ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K)) := by
    refine (D.array_slice σ θ c ht).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hη.2)
      (traceCost_nonneg _ (by positivity))
  have h₁ (y : R₂) : ‖Q.A.magnitude ((D.chart σ θ).planeField c F) (t,y)‖ ≤
      √(∑ I, D.toBackground.array ((D.chart σ θ).face c (t,y)) I ^ 2) +
        (‖Q.list (chiField D.T σ θ) (t,y)‖ + ‖Q.list (secondField D.T σ θ) (t,y)‖) := by
    have hc := Q.magnitude_frame (chiField D.T σ θ) (t,y)
    have hk := Q.magnitude_frame (secondField D.T σ θ) (t,y)
    rw [Q.magnitude_frame,Real.norm_of_nonneg (frameLength_nonneg _ _)]
    refine (hF (t,y) ht).trans (add_le_add le_rfl (le_of_eq ?_))
    rw [← hc,← hk]
    rfl
  refine (eLpNorm_mono_real h₁).trans ((eLpNorm_add_le c₀.aestronglyMeasurable
    (c₁.add c₂).aestronglyMeasurable (by norm_num)).trans ?_)
  refine (add_le_add b₀ ((eLpNorm_add_le c₁.aestronglyMeasurable c₂.aestronglyMeasurable
    (by norm_num)).trans (add_le_add b₁ b₂))).trans_eq ?_
  have h₂ := traceCost_nonneg (Fin 3 × Fin 3 × Fin 3) (K := K^5) (by positivity)
  have h₃ := (traceFactor_pos hK₀ 0 2).le
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),turnConstant]
  congr 1
  ring

/-! ### The cut coefficients -/

section Coefficients
variable (hm : m ≤ 3)
include hm

/-- A cut scalar on the face is a multiplier. -/
theorem scalar_coefficient {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) {M₀ M₁ : ℝ}
    (h₀ : ∀ q ∈ Lapse.slab S, |f q| ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₁ : ∀ t ∈ Icc 0 S, eLpNorm (fun y => (D.planar σ θ c).A.magnitude
      ((D.chart σ θ).planeField c fun p => Optical.AngularGeometry.one
        ((D.T.phase σ).gradP θ f p)) (t,y)) 2 volume ≤
        ENNReal.ofReal M₁) :
    SliceCoefficient S (fun z => D.cutoff σ θ c x₀ m z.2 * f ((D.chart σ θ).face c z))
      (cutEntryCost K Λ 0 * (M₀+M₁)) := by
  let Q := D.planar σ θ c
  have hg : ContDiffOn ℝ ∞ (fun z => f ((D.chart σ θ).face c z)) 𝓧 :=
    section_smooth (D.chart σ θ) c hf
  have h (t : ℝ) (ht : t ∈ Icc 0 S) := scalar_entry (Q.A.leaf t ht)
    (D.graph_cutoffs_face σ θ c x₀) hm (slice_smooth hg ht)
      (fun y => h₀ _ ⟨ht,mem_univ _⟩) hM₁ (le_trans (le_of_eq (eLpNorm_congr_norm_ae
        (.of_forall fun y => by
          rw [Q.magnitude_frame,frameLength_single,Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2)
            (section_gradient (D.chart σ θ) c hf (z := (t,y)) ⟨ht,mem_univ _⟩ _))))) (h₁ t ht))
  exact ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩

/-- A component of a cut covector field on the face is a multiplier. -/
theorem covector_coefficient {F : SlotField 1} (hF : (D.T.phase σ).ScreenTensor θ F) {M₀ M₁ : ℝ}
    (h₀ : ∀ z : ℝ × R₂, z.1 ∈ Icc 0 S →
      frameLength ((D.planar σ θ c).screen z) (F ((D.chart σ θ).face c z)) ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₁ : ∀ t ∈ Icc 0 S, eLpNorm (fun y => (D.planar σ θ c).A.magnitude
      ((D.chart σ θ).planeField c ((D.T.phase σ).nabla θ F)) (t,y)) 2 volume ≤
        ENNReal.ofReal M₁) (b : Fin 2) :
    SliceCoefficient S (fun z => D.cutoff σ θ c x₀ m z.2 *
      F ((D.chart σ θ).face c z) ![(D.planar σ θ c).screen z b])
        (cutEntryCost K Λ 1 * (M₀+M₁)) := by
  let Q := D.planar σ θ c
  have hs := FaceSetting.planeField_smooth (D.chart σ θ) c (FaceSetting.tensor_smooth hF)
  have h (t : ℝ) (ht : t ∈ Icc 0 S) := covector_entry (Q.A.leaf t ht)
    (D.graph_cutoffs_face σ θ c x₀) hm
      (B := fun y => (D.chart σ θ).planeField c F (t,y))
      (fun I J => contDiffOn_univ.mp ((hs I J).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hx => ⟨ht,hx⟩))
      (fun y => (Q.magnitude_frame F (t,y)).trans_le (h₀ (t,y) ht)) hM₁
      (le_trans (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun y => by
        exact (congrArg (fun G => ‖Sharp.Frame.components (Q.A.e t y) 0 2 G‖)
          (Q.gradient_planeField hF ht y)).trans
            (norm_norm (Sharp.Frame.components (Q.A.e t y) 0 2 _)).symm))) (h₁ t ht)) b
  have he (t : ℝ) (y : R₂) (ht : t ∈ Icc 0 S) :
      (Q.A.leaf t ht).list (fun y => (D.chart σ θ).planeField c F (t,y)) y (fun _ => b) =
        F ((D.chart σ θ).face c (t,y)) ![Q.screen (t,y) b] := Q.list_one F (t,y) fun _ => b
  refine ⟨fun t ht => ?_,fun t ht => ?_⟩
  · have h₂ := (h t ht).1
    simp only [he t _ ht] at h₂
    exact h₂
  · have h₂ := (h t ht).2
    simp only [he t _ ht] at h₂
    exact h₂

variable (C : Cutoff)
include C

theorem frame_coefficient (j : Fin 3) (b : Fin 2) : SliceCoefficient S (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.toBackground.flatFrame σ θ j ((D.chart σ θ).face c z)
      ![(D.planar σ θ c).screen z b]) (coefficientCost K Λ (traceFactor K 0 2)) :=
  (D.covector_coefficient σ θ c x₀ hm (D.toBackground.flatFrame_tensor σ θ j)
    (fun _ hz => D.toBackground.flatFrame_le σ θ hz ((D.planar σ θ c).screen_frame hz) j)
    (turnConstant_nonneg D.one D.traceFactor_nonneg) (fun _ ht => D.turn_slice σ θ c C (fun _ hz =>
      D.toBackground.nabla_flatFrame_le σ θ hz ((D.planar σ θ c).screen_frame hz) j) ht) b).mono
        (coefficient_sizes D.one D.traceFactor_nonneg (D.cutoff_bounds σ θ c x₀ m hm).1).2.2.2.2

theorem unit_coefficient (i : Fin 3) : SliceCoefficient S (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.toBackground.normalComp σ θ i ((D.chart σ θ).face c z))
      (coefficientCost K Λ (traceFactor K 0 2)) :=
  (D.scalar_coefficient σ θ c x₀ hm (D.toBackground.normalComp_smooth σ θ i)
    (fun _ hq => D.toBackground.normalComp_le σ θ hq.1 i)
    (turnConstant_nonneg D.one D.traceFactor_nonneg)
    (fun _ ht => D.turn_slice σ θ c C (F := D.toBackground.normalD σ θ i) (fun _ hz =>
      D.toBackground.normalD_le σ θ hz ((D.planar σ θ c).screen_frame hz) i) ht)).mono
        (coefficient_sizes D.one D.traceFactor_nonneg (D.cutoff_bounds σ θ c x₀ m hm).1).2.2.1

omit C in
theorem comp_coefficient (hv : ‖v‖ = 1) (l : Fin 3) : SliceCoefficient S (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.toBackground.comp σ θ v l ((D.chart σ θ).face c z))
      (coefficientCost K Λ (traceFactor K 0 2)) := by
  have hK := componentConstant_nonneg D.one
  exact (D.scalar_coefficient σ θ c x₀ hm (D.toBackground.comp_smooth σ θ v l)
    (fun q hq => (D.toBackground.comp_abs_le σ θ v hq.1 l).trans (D.bounded σ θ v hv q hq)) hK
    (fun _ ht => (D.component_bound σ θ c hv l ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK D.range.2)))).mono
        (coefficient_sizes D.one D.traceFactor_nonneg (D.cutoff_bounds σ θ c x₀ m hm).1).2.1

omit C in
theorem angular_coefficient (hv : ‖v‖ = 1) (b : Fin 2) : SliceCoefficient S (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.toBackground.flatW σ θ v ((D.chart σ θ).face c z)
      ![(D.planar σ θ c).screen z b]) (coefficientCost K Λ (traceFactor K 0 2)) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  refine (D.covector_coefficient σ θ c x₀ hm (D.toBackground.flatW_tensor σ θ v)
    (fun z hz => ?_) hK (fun t ht => ?_) b).mono
      (coefficient_sizes D.one D.traceFactor_nonneg (D.cutoff_bounds σ θ c x₀ m hm).1).2.2.2.1
  · exact ((D.planar σ θ c).magnitude_frame _ z).symm.trans_le (D.faceW_le σ θ c hv hz z.2)
  · refine le_trans (le_of_eq (eLpNorm_congr_ae (.of_forall fun y => ?_)))
      (((D.normal_slice σ θ c hv ht).1).trans (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right hK D.range.2)))
    exact (congrArg (fun G => ‖Sharp.Frame.components ((D.planar σ θ c).A.e t y) 0 2 G‖)
      ((D.planar σ θ c).gradient_planeField (D.toBackground.flatW_tensor σ θ v) ht y)).symm

end Coefficients

end SlabData
end Curvature.Optical.Alignment
