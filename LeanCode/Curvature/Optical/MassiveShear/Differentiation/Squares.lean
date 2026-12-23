import Curvature.Optical.MassiveShear.Differentiation.Moments

/-!
# Square integrable arrays on the cuts

For `st:a19-massive-shear:differentiation`. The change from the optical to the parallel chart of a
cut preserves the area, and the area of the optical chart is comparable to the Lebesgue measure.
Symbols of order `3/2` and moderate arrays of order `-1` are square integrable on every cut over the
patch.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Differentiation (region region_open Weighted)
open Heat.Parameter (Time)
open Massive (W₂)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {P : Patch} {V : ℝ} {F G : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {s : ℝ} {f g : ℝ × Space × X → F}

variable (D P V) in
/-- Arrays which are square integrable on the cuts over a patch with bounded phase. -/
def SquareOn (f : ℝ × Space × X → F) : Prop :=
  ∀ (t : Time S) (v : ℝ) (ϑ : X), |v| < V → ϑ ∈ interior P.K →
    MemLp (fun y => f (t.val,(D.face v (P.ang ϑ)).x (t.val,y),ϑ)) 2 (D.cut v (P.ang ϑ) t).area

omit [NormedSpace ℝ F] in
/-- Square integrability in the optical chart is sufficient. -/
theorem SquareOn.of_optical (hf : ∀ (t : Time S) (v : ℝ) (ϑ : X), |v| < V → ϑ ∈ interior P.K →
    MemLp (fun y => f (D.pointA P t.val v ϑ y)) 2 volume) : SquareOn D P V f := by
  intro t v ϑ hv hk
  obtain ⟨c,hc⟩ := D.pinned P
  have hϑ : ϑ ∈ P.W := P.subset (interior_subset hk)
  have h₁ := ((hc t v ϑ hϑ).memLp (hf t v ϑ hv hk)).comp_measurePreserving
    (D.passage v t P hϑ).preserving
  have h₂ : (fun y => f (D.pointA P t.val v ϑ y)) ∘ (D.passage v t P hϑ).map =
      fun y => f (t.val,(D.face v (P.ang ϑ)).x (t.val,y),ϑ) := funext fun y => by
    change f (t.val,D.invA P (t.val,(v,D.change v t P y),ϑ),ϑ) = _
    rw [D.change_point]
  rwa [h₂] at h₁

omit [NormedSpace ℝ F] in
theorem SquareOn.add (hf : SquareOn D P V f) (hg : SquareOn D P V g) :
    SquareOn D P V fun z => f z + g z := fun t v ϑ hv hk => (hf t v ϑ hv hk).add (hg t v ϑ hv hk)

/-- The optical coordinates of a point of an optical cut. -/
theorem Prepared.place_point {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) (ϑ y : X) :
    D.place P (D.pointA P t v ϑ y) = ((v,ϑ),y) := by
  have h₁ := D.coordinates.map_inv P ht (v,y) ϑ
  change ((D.phaseA P (t,D.invA P (t,(v,y),ϑ),ϑ),ϑ),(D.mapA P (t,D.invA P (t,(v,y),ϑ),ϑ)).2) = _
  rw [← D.mapA_fst,h₁]

theorem Prepared.point_region {t : ℝ} (ht : t ∈ Icc 0 S) {v : ℝ} (hv : |v| < V) {ϑ : X}
    (hk : ϑ ∈ interior P.K) (y : X) : D.pointA P t v ϑ y ∈ D.patchRegion P V := by
  refine ⟨⟨ht,mem_univ _,hk⟩,?_⟩
  have h₁ : D.phaseA P (D.pointA P t v ϑ y) = v :=
    congrArg (fun q : (ℝ × X) × X => q.1.1) (D.place_point (P := P) ht v ϑ y)
  rwa [h₁]

/-- The pointwise bound of a symbol at the points of an optical cut. -/
theorem symbol_label (hf : Symbol (D.box P.toWindow) s f) (t : Time S) (v : ℝ) {ϑ : X}
    (hk : ϑ ∈ P.K) : ContDiff ℝ ∞ (fun y => f (D.pointA P t.val v ϑ y)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f (D.pointA P t.val v ϑ y)‖ ≤ C * weight y ^ (-s) := by
  refine ⟨D.exterior.label_smooth P D.coordinates hf.smooth t.property v (P.subset hk),?_⟩
  obtain ⟨C,h₀,hC⟩ := (D.coordinates.pull P D.exterior hf).bound 0 |v|
  refine ⟨C,h₀,fun y => ?_⟩
  have h₁ := hC t.val t.property (v,y) le_rfl ϑ hk
  rwa [norm_iteratedFDeriv_zero] at h₁

/-- Symbols of order `3/2` are square integrable. -/
theorem Symbol.square (hf : Symbol (D.box P.toWindow) s f) (hs : 3/2 ≤ s) :
    SquareOn D P V f := by
  refine .of_optical fun t v ϑ _ hk => ?_
  obtain ⟨h₁,C,h₀,hC⟩ := symbol_label hf t v (interior_subset hk)
  refine (Differentiation.weight_memLp.const_smul C).mono h₁.continuous.aestronglyMeasurable
    (.of_forall fun y => (hC y).trans ?_)
  rw [Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg
    (mul_nonneg h₀ (Real.rpow_nonneg (weight_pos y).le _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_le_weight y) (by linarith)) h₀

/-- Moderate arrays of order `-1` are square integrable. -/
theorem Moderate.square (hf : Moderate D P V s f) (hs : -1 ≤ s) : SquareOn D P V f := by
  refine .of_optical fun t v ϑ hv hk => ?_
  induction hf with
  | zero => exact MemLp.zero'
  | @term A w ℓ hA hw =>
    obtain ⟨h₁,C,h₀,hC⟩ := symbol_label hA t v (interior_subset hk)
    have hq : (v,ϑ) ∈ region (D.box P.toWindow) V := ⟨hv,hk⟩
    obtain ⟨C',hC'⟩ := hw.bounds hq
    have he (y : X) : ℓ (w (D.place P (D.pointA P t.val v ϑ y))
        (projIcc 0 S D.pos.le (D.pointA P t.val v ϑ y).1)) • A (D.pointA P t.val v ϑ y) =
          ℓ (w ((v,ϑ),y) t) • A (D.pointA P t.val v ϑ y) := by
      rw [D.place_point t.property]
      change ℓ (w ((v,ϑ),y) (projIcc 0 S D.pos.le t.val)) • _ = _
      rw [projIcc_val]
    simp only [he]
    have h₂ := weighted_slice hw hq t
    refine (hC' t).1.of_le_mul (c := ‖ℓ‖*C) ?_ (.of_forall fun y => ?_)
    · exact ((ℓ.continuous.comp h₂.continuous).smul h₁.continuous).aestronglyMeasurable
    · have h₃ : weight y ^ (-s) ≤ weight y := by
        refine (Real.rpow_le_rpow_of_exponent_le (one_le_weight y)
          (by linarith : -s ≤ 1)).trans_eq (Real.rpow_one _)
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (weight_pos y).le]
      calc ‖ℓ (w ((v,ϑ),y) t)‖ * ‖A (D.pointA P t.val v ϑ y)‖
          ≤ (‖ℓ‖ * ‖w ((v,ϑ),y) t‖) * (C * weight y) :=
            mul_le_mul (ℓ.le_opNorm _) ((hC y).trans (mul_le_mul_of_nonneg_left h₃ h₀))
              (norm_nonneg _) (by positivity)
        _ = ‖ℓ‖*C*(weight y * ‖w ((v,ϑ),y) t‖) := by ring
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | congr _ he h₁ =>
    exact (memLp_congr_ae (.of_forall fun y => he _ (D.point_region t.property hv hk y))).mpr h₁

end Curvature.Optical.MassiveShear
