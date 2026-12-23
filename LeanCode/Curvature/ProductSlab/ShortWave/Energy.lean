import Curvature.ProductSlab.ShortWave.Window

/-!
# The energy of an entry on a window

For Theorem `st:a25-short-atoms:wave`. The faces of the window are the intersections of positive
time length of the faces of the prefix with the window, so both descriptions of the face norms
agree. On a slice the derivative `T(dφ)` is `d(Tφ)` up to the bracket, which the common chart bounds
by `(2K+6)R` when Y and a third of the weighted pair norm are at most R. With the estimates of the
completed wave the energy `𝓔(φ;I)` is at most `C_h` times the cap norm at the left end plus a
norm of the source.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (shrink windowIn windowLeft)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut
open Restart.Completed (Graph sizeTwo sizeZ)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

/-- The norm `‖∇_P(dφ)‖_{L²(H_I)} + ‖ℓ(dφ)‖_{L²(H_I)}` on the part `H_I = H ∩ {t ∈ I}` of a face H
of the prefix, for the measure `n dt dA_t`. -/
def Face.windowNorm (H : Face D D.full) (I : Window S) (φ : D.full.J × Space → ℝ) : ℝ≥0∞ :=
  eLpNorm (H.screenArray φ) 2 (H.measure.restrict {q | q.1.val ∈ Icc I.a I.b}) +
    eLpNorm (H.rayArray φ) 2 (H.measure.restrict {q | q.1.val ∈ Icc I.a I.b})

/-- The energy `𝓔(φ;I)`, the supremum over I of `‖d²φ‖₂ + ‖T(dφ)‖₂` and the supremum over the faces
of the prefix of the norms on `H_I`. -/
def Data.entryEnergy (D : Data S) (I : Window S) (φ : D.full.J × Space → ℝ) : ℝ≥0∞ :=
  (⨆ t : I.J, D.norm I 2 (secondLen (D.setting I) (D.over I φ)) t +
    D.norm I 2 (mixedLen (D.setting I) (D.over I φ)) t) + ⨆ H : Face D D.full, H.windowNorm I φ

section Faces

variable (I : Window S) {φ : D.full.J × Space → ℝ} (hφ : SmoothScalar A φ)
include hφ

theorem over_d (i : Fin 3) : (fun q => (D.setting I).d (D.over I φ) q i) =
    (fun q => (D.setting D.full).d φ q i) ∘ cut (K := I.J) (J := D.full.J) I.sub :=
  funext fun q => congrFun (D.d_cut (V := I) (W := D.full) I.sub hφ.mdifferentiable q) i

/-- A face of the window is a face of the prefix with the same norm. -/
theorem Face.window_extend (L : Face D I) :
    (L.extend (W := D.full) I.sub).windowNorm I φ = L.derivNorm (D.over I φ) := by
  have e := cut_measurableEmbedding (K := I.J) (J := D.full.J) I.sub
  have hm := L.extend_measure (W := D.full) I.sub
  have hr : (L.extend (W := D.full) I.sub).measure.restrict {q | q.1.val ∈ Icc I.a I.b} =
      (L.extend (W := D.full) I.sub).measure := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [hm]
    exact e.ae_map_iff.mpr (.of_forall fun q => q.1.2)
  have hi (i : Fin 3) := smooth_d (D.setting D.full) hφ i
  have h₁ : (L.extend (W := D.full) I.sub).screenArray φ ∘ cut (K := I.J) (J := D.full.J) I.sub =
      L.screenArray (D.over I φ) := by
    refine funext fun q => congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [over_d I hφ]
    exact congrArg (· ^ 2) (L.extend_screen (W := D.full) I.sub (hi i) q).symm
  have h₂ : (L.extend (W := D.full) I.sub).rayArray φ ∘ cut (K := I.J) (J := D.full.J) I.sub =
      L.rayArray (D.over I φ) := by
    refine funext fun q => congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [over_d I hφ]
    exact congrArg (· ^ 2) (L.extend_ray (W := D.full) I.sub (hi i).mdifferentiable q).symm
  rw [Face.windowNorm,hr,hm,e.eLpNorm_map_measure,e.eLpNorm_map_measure,h₁,h₂,Face.derivNorm,
    L.herm_screen_real,L.herm_ray_real]
  rfl

/-- The part of a face over the window is null or a face of the window. -/
theorem Face.window_le (H : Face D D.full) :
    H.windowNorm I φ ≤ ⨆ L : Face D I, L.derivNorm (D.over I φ) := by
  rcases H.trim_cases (V := I) I.sub with h₀ | ⟨L,-,-,-,-,-,hm,hd⟩
  · have h₁ : H.measure.restrict {q | q.1.val ∈ Icc I.a I.b} = 0 := h₀
    rw [Face.windowNorm,h₁,eLpNorm_measure_zero,eLpNorm_measure_zero,add_zero]
    exact zero_le
  · refine le_trans (le_of_eq ?_) (le_iSup (fun L : Face D I => L.derivNorm (D.over I φ)) L)
    have e := cut_measurableEmbedding (K := I.J) (J := D.full.J) I.sub
    have h₀ : H.measure.restrict {q | q.1.val ∈ Icc I.a I.b} =
        L.measure.map (cut (K := I.J) (J := D.full.J) I.sub) := hm.symm
    have hi (i : Fin 3) := smooth_d (D.setting D.full) hφ i
    have h₁ : H.screenArray φ ∘ cut (K := I.J) (J := D.full.J) I.sub =
        L.screenArray (D.over I φ) := by
      refine funext fun q => congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
      rw [over_d I hφ]
      exact congrArg (· ^ 2) (hd _ (hi i) q).1.symm
    have h₂ : H.rayArray φ ∘ cut (K := I.J) (J := D.full.J) I.sub = L.rayArray (D.over I φ) := by
      refine funext fun q => congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
      rw [over_d I hφ]
      exact congrArg (· ^ 2) (hd _ (hi i) q).2.symm
    rw [Face.windowNorm,h₀,e.eLpNorm_map_measure,e.eLpNorm_map_measure,h₁,h₂,Face.derivNorm,
      L.herm_screen_real,L.herm_ray_real]
    rfl

/-- The faces of the prefix cut to the window and the faces of the window have the same norms. -/
theorem face_window :
    (⨆ H : Face D D.full, H.windowNorm I φ) = ⨆ L : Face D I, L.derivNorm (D.over I φ) :=
  le_antisymm (iSup_le fun H => H.window_le I hφ) (iSup_le fun L =>
    (L.window_extend I hφ).symm.trans_le (le_iSup (fun H : Face D D.full => H.windowNorm I φ) _))

end Faces

/-- The ordered derivative `T(dφ)` on a slice, with the cost of the bracket. -/
theorem RealPath.mixed_le {θ : Ioc (0:ℝ) 1} {φ : W.J × Space → ℝ} {y : C(Icc W.a W.b, Graph θ)}
    (H : RealPath D.toFramed W φ y) (hc : CommonChart D W Λ K ε M η) (t : W.J) {R : ℝ≥0∞}
    (h₁ : D.secondNorm W φ t + D.gradTimeNorm W φ t ≤ R)
    (h₂ : ENNReal.ofReal η * D.gradNorm W φ t ≤ 3 * R) :
    D.norm W 2 (mixedLen (D.setting W) φ) t ≤
      D.gradTimeNorm W φ t + (2 * ENNReal.ofReal K + 6) * R := by
  have hb : ENNReal.ofReal (K * (M * ε)) ≤ ENNReal.ofReal η :=
    ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hc.threshold)
  have hb₁ : ENNReal.ofReal (K * (M * ε)) ≤ 1 :=
    hb.trans (ENNReal.ofReal_le_one.mpr hc.weight_le)
  have k₁ := Framed.slice_add (D := D.toFramed) one_le_two
    (gradLen_continuous (D.setting W) (smooth_T (D.setting W) H.smooth))
    (bracketLen_continuous (D.setting W) H.smooth) (fun z => mixedLen_nonneg _ _ _)
    (fun z => mixed_length _ _) t
  have k₂ := Framed.bracket_slice hc.coefficients H.smooth t
  have k₃ := Framed.gradLen_three (D := D.toFramed) H.smooth t
  have k₄ := H.gradient_six hc t
  have k₅ := H.velocity_six hc t
  have g₁ : D.gradNorm W φ t = D.norm W 2 (gradLen (D.setting W) φ) t := by
    rw [Framed.gradNorm,herm_gradLen_real]
  have g₂ : D.gradTimeNorm W φ t =
      D.norm W 2 (gradLen (D.setting W) ((D.setting W).T φ)) t := by
    rw [Framed.gradTimeNorm,herm_gradT_real]
  rw [← g₁] at k₃
  rw [← g₂] at k₁
  refine k₁.trans (add_le_add_right (k₂.trans ?_) _)
  set b := ENNReal.ofReal (K * (M * ε))
  set κ := ENNReal.ofReal K
  set τ := D.gradTimeNorm W φ t
  set σ := D.secondNorm W φ t
  set γ := D.gradNorm W φ t
  calc _ ≤ b * (κ * τ) + 2 * b * (γ + κ * σ) :=
        add_le_add (mul_le_mul_right k₅ _) (mul_le_mul_right (k₃.trans (add_le_add_right k₄ _)) _)
    _ = b * (κ * τ) + 2 * (b * (κ * σ)) + 2 * (b * γ) := by ring
    _ ≤ 1 * (κ * τ) + 2 * (1 * (κ * σ)) + 2 * (3 * R) := by
        exact add_le_add (add_le_add (mul_le_mul_left hb₁ _)
          (mul_le_mul_right (mul_le_mul_left hb₁ _) _))
          (mul_le_mul_right ((mul_le_mul_left hb _).trans h₂) _)
    _ ≤ (1 * (κ * τ) + 2 * (1 * (κ * σ)) + 2 * (3 * R)) + κ * τ := le_self_add
    _ = 2 * κ * (σ + τ) + 6 * R := by ring
    _ ≤ 2 * κ * R + 6 * R := by gcongr
    _ = _ := by ring

namespace Entry

variable {φ : D.full.J × Space → ℝ} {y : C(Icc 0 S, Graph (chartWeight η))} {F : HomForcing 0 S}
  (H : Entry D.toFramed φ y F) (hc : CommonChart D D.full Λ K ε M η) (I : Window S)
include H hc

/-- The energy in terms of the norm Y of the smooth function and the bound of its pairs. -/
theorem energy_bound {R : ℝ≥0∞} (hY : D.Y I (D.over I φ) ≤ R)
    (hG : ∀ t : I.J, ENNReal.ofReal η * D.gradNorm I (D.over I φ) t ≤ 3 * R) :
    D.entryEnergy I φ ≤ ENNReal.ofReal (1 + 3 * (3 + 2 * K)) * R := by
  have hK : 0 ≤ K := zero_le_one.trans hc.cut.one_le
  have hC : ENNReal.ofReal (1 + 3 * (3 + 2 * K)) = 10 + 6 * ENNReal.ofReal K := by
    rw [show 1 + 3 * (3 + 2 * K) = 10 + 6 * K by ring,ENNReal.ofReal_add (by norm_num)
      (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  have hc' := (hc.restrict I.sub).1
  have hs (t : I.J) : D.secondNorm I (D.over I φ) t + D.gradTimeNorm I (D.over I φ) t ≤ R :=
    (le_iSup (fun t => D.secondNorm I (D.over I φ) t + D.gradTimeNorm I (D.over I φ) t) t).trans
      (le_self_add.trans hY)
  have hm (t : I.J) := (H.window I).mixed_le hc' t (hs t) (hG t)
  have g (t : I.J) : D.norm I 2 (secondLen (D.setting I) (D.over I φ)) t =
      D.secondNorm I (D.over I φ) t := by rw [Framed.secondNorm,herm_secondLen_real]
  have h₁ : (⨆ t : I.J, D.norm I 2 (secondLen (D.setting I) (D.over I φ)) t +
      D.norm I 2 (mixedLen (D.setting I) (D.over I φ)) t) ≤
      (⨆ t, D.secondNorm I (D.over I φ) t + D.gradTimeNorm I (D.over I φ) t) +
        (2 * ENNReal.ofReal K + 6) * R := by
    refine iSup_le fun t => ?_
    rw [g t]
    refine (add_le_add_right (hm t) _).trans ?_
    rw [← add_assoc]
    exact add_le_add_left (le_iSup
      (fun t => D.secondNorm I (D.over I φ) t + D.gradTimeNorm I (D.over I φ) t) t) _
  rw [Data.entryEnergy,face_window I H.smooth,hC]
  calc _ ≤ ((⨆ t, D.secondNorm I (D.over I φ) t + D.gradTimeNorm I (D.over I φ) t) +
          (2 * ENNReal.ofReal K + 6) * R) + ⨆ L : Face D I, L.derivNorm (D.over I φ) :=
        add_le_add_left h₁ _
    _ = D.Y I (D.over I φ) + (2 * ENNReal.ofReal K + 6) * R := by
        rw [Data.Y,add_right_comm]
    _ ≤ R + (2 * ENNReal.ofReal K + 6) * R := add_le_add_left hY _
    _ ≤ (R + (2 * ENNReal.ofReal K + 6) * R) + (3 + 4 * ENNReal.ofReal K) * R := le_self_add
    _ = _ := by ring

/-- The norm Y with classical derivatives and the energy `𝓔(φ;I)` in terms of the cap norm at the
left end and the source, for both norms of the source. -/
theorem energy : D.pathY I (y.comp (windowIn I)) = D.Y I (D.over I φ) ∧
    ∀ B ∈ ({D.homNorm I (shrink I.sub F),D.homTime I (shrink I.sub F)} : Set ℝ≥0∞),
      let R := sizeTwo (D.leaf I.a) (y (windowIn I (windowLeft I))) + ENNReal.ofReal η *
        sizeZ (D.leaf I.a) (Graph.position (y (windowIn I (windowLeft I)))) + B
      D.Y I (D.over I φ) ≤ ENNReal.ofReal (chartConstant K) * R ∧
      D.entryEnergy I φ ≤ ENNReal.ofReal (chartConstant K * (1 + 3 * (3 + 2 * K))) * R := by
  have hc' := (hc.restrict I.sub).1
  have e := H.window_equation I hc
  have hw := H.window I
  have hY := hw.path_Y hc' e
  let s : I.J := ⟨I.a,left_mem_Icc.mpr I.lt.le⟩
  have b := hc'.graph_wave_bound e s
  have w := hc'.graph_weighted e s le_rfl hc'.weight_le
  have hC : 0 ≤ chartConstant K := zero_le_one.trans (one_le_chartConstant hc.cut.one_le)
  refine ⟨hY,fun B hB => ?_⟩
  intro R
  have key : D.pathY I (y.comp (windowIn I)) ≤ ENNReal.ofReal (chartConstant K) * R ∧
      (⨆ t : I.J, (sizeTwo (D.leaf t) (y.comp (windowIn I) t) + ENNReal.ofReal η *
        sizeZ (D.leaf t) (Graph.position (y.comp (windowIn I) t)))) ≤
          ENNReal.ofReal (3 * chartConstant K) * R := by
    rcases hB with rfl | rfl
    · have he : R = sizeTwo (D.leaf s) (y.comp (windowIn I) s) + D.homNorm I (shrink I.sub F) +
          ENNReal.ofReal η * sizeZ (D.leaf s) (Graph.position (y.comp (windowIn I) s)) :=
        add_right_comm _ _ _
      rw [he]
      exact ⟨b.1.1,w.1⟩
    · have he : R = sizeTwo (D.leaf s) (y.comp (windowIn I) s) + D.homTime I (shrink I.sub F) +
          ENNReal.ofReal η * sizeZ (D.leaf s) (Graph.position (y.comp (windowIn I) s)) :=
        add_right_comm _ _ _
      rw [he]
      exact ⟨b.2.1,w.2⟩
  have h₁ := hY.symm.trans_le key.1
  refine ⟨h₁,?_⟩
  rw [mul_comm (chartConstant K),ENNReal.ofReal_mul' hC,mul_assoc]
  refine H.energy_bound hc I h₁ fun t => ?_
  rw [(hw.spatial t).2.1,← mul_assoc,← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul (by norm_num)]
  exact le_add_self.trans ((le_iSup (fun t : I.J => sizeTwo (D.leaf t) (y.comp (windowIn I) t) +
    ENNReal.ofReal η * sizeZ (D.leaf t) (Graph.position (y.comp (windowIn I) t))) t).trans key.2)

end Entry

end Curvature.ProductSlab
