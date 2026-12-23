import Curvature.Optical.MassiveShear.AngularGradient
import Curvature.Optical.MassiveShear.Comparison.Regular
import Curvature.Optical.MassiveShear.Estimates.FaceMeasure
import Curvature.Optical.MassiveShear.Estimates.Realize

/-!
# The localized fields on their own faces

For Theorem `st:a19-shear-sector:comparison`. On the slab `|X| ≤ Cη` by the endpoint estimate, and
where the cutoff is not one the shear itself is at most `C_eη`. So `X° = ιX + (1-ι)χ̂` is of size
`η` at every point. The bounds of `X` and `χ̂` in `L²` on the cuts and `S ≤ 1` give its norm in `L²`
on the faces, and the sixth norm follows. The remainder satisfies `|Y°| ≤ |Y|`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space planeAt)
open AngularGeometry (two)
open Buffer (Step)
open Heat.Parameter (Time)
open PhaseSlab (chiHat)
open Sharp (X)

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
include H

/-- On every cut the size of `X` is at most the norm of the pair `(X,V)`. -/
theorem Split.inner_first_le (t : Time S) (y : X) :
    D.mag θ (fun p => U p θ) ((D.face v θ).Φ (t.val,y)) ≤ ‖D.components v θ U Z (t.val,y)‖ := by
  have h₁ := (H.component_sizes v θ t y).1
  have h₂ : D.at U t ((D.sheet v θ t).Φ y) θ = U ((D.sheet v θ t).Φ y) θ :=
    (H.at_value t ((D.sheet v θ t).κ y) θ).1
  rwa [h₂] at h₁

/-- The field `X` is of size `η` at every point of the slab. -/
theorem Split.first_size {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    D.phase.size p θ (U p θ) ≤ splitCost T prof * η := by
  obtain ⟨y,hy⟩ := D.exists_label hp θ
  have h₁ := (H.inner_first_le (D.phase.u (p.1,p.2,θ)) θ ⟨p.1,hp⟩ y).trans
    ((H.components_order (D.phase.u (p.1,p.2,θ)) θ ⟨p.1,hp⟩).2 y)
  rwa [hy] at h₁

/-- The field `X` is of size `η` in area `L²` on every cut. -/
theorem Split.first_leaf (t : Time S) : (D.face v θ).leaf 2 (D.mag θ fun p => U p θ) t.val ≤
    ENNReal.ofReal (2*splitCost T prof*η) := by
  have h₁ : (D.face v θ).leaf 2 (D.mag θ fun p => U p θ) t.val ≤
      eLpNorm (fun y => D.components v θ U Z (t.val,y)) 2 (D.cut v θ t).area :=
    eLpNorm_mono fun y => (Real.norm_of_nonneg (D.phase.size_nonneg _)).trans_le
      (H.inner_first_le v θ t y)
  have h₂ := (Sharp.Frame.leaf_two (D.plane v θ t).plane
    fun y => D.components v θ U Z (t.val,y)).1
  have h₃ : ENNReal.ofReal (√2) ≤ ENNReal.ofReal 2 :=
    ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left two_pos.le).mpr (by norm_num))
  refine h₁.trans (h₂.trans ((mul_le_mul' h₃ (H.components_order v θ t).1.two).trans_eq ?_))
  rw [← ENNReal.ofReal_mul two_pos.le,mul_assoc]

end Prepared

section Norms

/-- A function which is bounded by `C` in `L²` and almost everywhere is bounded by `C` in `L⁶`. -/
theorem Comparison.six_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {C : ℝ≥0∞} (hC : C < ⊤) (h₂ : eLpNorm f 2 μ ≤ C) (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    eLpNorm f 6 μ ≤ C := by
  have hp (n : ℕ) (hn : n ≠ 0) : eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (n : NNReal))
      (Nat.cast_ne_zero.mpr hn)
    simpa only [NNReal.coe_natCast,ENNReal.rpow_natCast,ENNReal.coe_natCast] using h
  have h₆ := hp 6 (by decide)
  have h₂' := hp 2 (by decide)
  simp only [Nat.cast_ofNat] at h₆ h₂'
  refine (ENNReal.pow_le_pow_left_iff (n := 6) (by decide)).mp ?_
  rw [h₆]
  calc ∫⁻ x, ‖f x‖ₑ ^ 6 ∂μ ≤ ∫⁻ x, C ^ 4 * ‖f x‖ₑ ^ 2 ∂μ := by
        refine lintegral_mono_ae (h.mono fun x hx => ?_)
        rw [show ‖f x‖ₑ ^ 6 = ‖f x‖ₑ ^ 4 * ‖f x‖ₑ ^ 2 by rw [← pow_add]]
        exact mul_le_mul_left (ENNReal.pow_le_pow_left hx) _
    _ = C ^ 4 * eLpNorm f 2 μ ^ 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC.ne),h₂']
    _ ≤ C ^ 4 * C ^ 2 := mul_le_mul_right (ENNReal.pow_le_pow_left h₂) _
    _ = C ^ 6 := by rw [← pow_add]

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) {r : ℕ}

/-- The size of a continuous tensor is continuous along the closed face. -/
theorem Face.tensor_continuousOn {A : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hA : ContinuousOn A (Icc 0 S ×ˢ (univ : Set Space))) :
    ContinuousOn (G.mag θ A ∘ F.Φ) (ClosedData.cylinder 0 S X) :=
  (F.comp_continuousOn hA).norm.congr fun _ hz => (F.norm_comp hz A).symm

/-- A bound of the area norms on all cuts gives the norm on the face, since `S ≤ 1`. -/
theorem Face.bulk_two_le {g : ℝ × Space → ℝ}
    (hg : ContinuousOn (g ∘ F.Φ) (ClosedData.cylinder 0 S X)) {C : ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 S, F.leaf 2 g t ≤ C) : F.bulk 2 g ≤ C := by
  have h₁ := F.bulk_power hg two_ne_zero
  simp only [Nat.cast_ofNat] at h₁
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [h₁]
  refine (setLIntegral_mono' measurableSet_Icc fun t ht =>
    ENNReal.pow_le_pow_left (n := 2) (h t ht)).trans ?_
  rw [setLIntegral_const,Real.volume_Icc,sub_zero]
  exact mul_le_of_le_one_right zero_le ((ENNReal.ofReal_le_ofReal G.le_one).trans_eq
    ENNReal.ofReal_one)

end Norms

namespace Localized

open Prepared (splitCost splitCost_nonneg)

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {φ : Step}
    {S h η Λ A I₀ C R Cₑ : ℝ} (L : Localized T prof φ S h η Λ A I₀ C R Cₑ) (θ : Sphere)

theorem cut_mem (x : Space) : L.buffer.ι x ∈ Icc (0:ℝ) 1 := φ.cut_range x

section Point

variable {p : ℝ × Space}

theorem bounded_le : L.phase.size p θ (L.bounded p θ) ≤
    L.phase.size p θ (L.U p θ) + L.phase.size p θ (two (chiHat L.phase p θ)) := by
  obtain ⟨h₀,h₁⟩ := L.cut_mem p.2
  rw [bounded]
  refine (L.phase.size_add _ _).trans ?_
  rw [L.phase.size_smul,L.phase.size_smul,abs_of_nonneg h₀,abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact add_le_add (mul_le_of_le_one_left (L.phase.size_nonneg _) h₁)
    (mul_le_of_le_one_left (L.phase.size_nonneg _) (by linarith))

theorem rest_le : L.phase.size p θ (L.rest p θ) ≤ L.phase.size p θ (L.residual L.U p θ) := by
  obtain ⟨h₀,h₁⟩ := L.cut_mem p.2
  rw [rest,L.phase.size_smul,abs_of_nonneg h₀]
  exact mul_le_of_le_one_left (L.phase.size_nonneg _) h₁

/-- `|X°| ≤ (C₀+C_e)η` at every point of the slab. -/
theorem bounded_size (hp : p.1 ∈ Icc 0 S) :
    L.phase.size p θ (L.bounded p θ) ≤ (splitCost T prof + Cₑ) * η := by
  have h₁ := L.split.first_size θ hp
  have hη := L.size.1
  rcases le_total ‖p.2‖ R with hx | hx
  · rw [(inside (L := L) hx).1]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (zero_le_one.trans L.one_le_Cₑ)) hη)
  · refine (L.bounded_le θ).trans ?_
    rw [add_mul]
    exact add_le_add h₁ (L.exterior_shear p.1 hp p.2 hx θ)

end Point

/-- The spatial Hilbert norm of a screen tensor is its size on the screen. -/
theorem hilbert_screen {r : ℕ} {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) (hF : AngularGeometry.pull (L.phase.proj p θ) (F p) = F p) :
    L.hilbert F p = ‖L.mag θ F p‖ₑ :=
  congrArg (‖·‖ₑ) (spatialLength_screen L.frame hp hF)

/-- The supremum of `X°` over all points and angles. -/
theorem supremum_le {I : Set ℝ} (hI : I ⊆ Icc 0 S) :
    L.supremum I L.bounded ≤ ENNReal.ofReal ((splitCost T prof + Cₑ) * η) := by
  refine iSup₂_le fun t ht => iSup_le fun x => iSup_le fun θ => ?_
  have hp : ((t,x) : ℝ × Space).1 ∈ Icc 0 S := hI ht
  rw [L.hilbert_screen θ hp (L.screen hp θ).1]
  exact (Real.enorm_of_nonneg (L.phase.size_nonneg _)).trans_le
    (ENNReal.ofReal_le_ofReal (L.bounded_size θ hp))

/-- The own norms from the norms on the prepared faces, for a bound of the length. -/
theorem own_le {I : Set ℝ} {r : ℕ} {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} {g : ℝ × Space → ℝ}
    {q N : ℝ≥0∞} (hg : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → spatialLength L.frame p (F p) ≤ g p)
    (hN : ∀ v, (L.face v θ).bulk q g ≤ N) : L.own I θ q F ≤ N := by
  refine iSup_le fun v => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((eLpNorm_mono_enorm_ae ?_).trans (((L.face v θ).bulk_eq L.coordinates q g).ge.trans (hN v)))
  filter_upwards [L.comparison.base.face_mem v θ] with p hp
  have h : ‖spatialLength L.frame p (F p)‖ₑ ≤ ‖g p‖ₑ := enorm_le_iff_norm_le.mpr
    ((Real.norm_of_nonneg (AngularGeometry.frameLength_nonneg _ _)).trans_le
      ((hg p hp.1).trans (le_abs_self _)))
  exact (enorm_enorm _).trans_le h

/-- The field `X°` in area `L²` on every cut. -/
theorem bounded_leaf (v : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    (L.face v θ).leaf 2 (L.mag θ fun p => L.bounded p θ) t ≤
      ENNReal.ofReal ((2*splitCost T prof + K)*η) := by
  have hz (y : X) : (t,y) ∈ ClosedData.cylinder 0 S X := ⟨ht,mem_univ _⟩
  have hc {A : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ}
      (hA : ContinuousOn A (Icc 0 S ×ˢ (univ : Set Space))) :
      Continuous fun y => L.mag θ A ((L.face v θ).Φ (t,y)) :=
    ((L.face v θ).tensor_continuousOn hA).comp_continuous (by fun_prop) hz
  have h₁ := L.split.first_leaf v θ ⟨t,ht⟩
  have h₂ : (L.face v θ).leaf 2 (L.mag θ fun p => two (chiHat L.phase p θ)) t ≤
      ENNReal.ofReal (K*η) := by
    obtain ⟨⟨h,-⟩,-⟩ := sum_terms (L.bounds v θ).ordinary
    refine le_trans ?_ ((le_self_add.trans (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
      (L.face v θ).leaf 2 (L.mag θ fun p => two (L.phase.jet p θ).chi) t +
        (L.face v θ).leaf 4 (L.mag θ fun p => two (L.phase.jet p θ).chi) t) t ht)).trans h)
    exact eLpNorm_mono_real fun y => (Real.norm_of_nonneg (L.phase.size_nonneg _)).trans_le
      (L.chiHat_size θ (p := (L.face v θ).Φ (t,y)) ht)
  have hη := L.size.1
  rw [add_mul,ENNReal.ofReal_add (by have := splitCost_nonneg T prof; positivity)
    (mul_nonneg (zero_le_one.trans ((L.bounds v θ).slices ⟨t,ht⟩).one) hη)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  refine (eLpNorm_mono_real fun y => (Real.norm_of_nonneg (L.phase.size_nonneg _)).trans_le
    (L.bounded_le θ)).trans (eLpNorm_add_le (hc (L.split.patchReg.1.angle_continuousOn L.pos
      θ)).aestronglyMeasurable (hc (L.shear_patch.1.angle_continuousOn L.pos
        θ)).aestronglyMeasurable one_le_two)

/-- The own norms of `X°`. -/
theorem bounded_own {I : Set ℝ} (hK : 0 ≤ K) :
    L.own I θ 2 (fun p => L.bounded p θ) ≤ ENNReal.ofReal ((2*splitCost T prof + K + Cₑ)*η) ∧
      L.own I θ 6 (fun p => L.bounded p θ) ≤
        ENNReal.ofReal ((2*splitCost T prof + K + Cₑ)*η) := by
  have hη := L.size.1
  have hs := splitCost_nonneg T prof
  have hC : 0 ≤ Cₑ := zero_le_one.trans L.one_le_Cₑ
  have h₀ (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) :
      spatialLength L.frame p (L.bounded p θ) ≤ L.mag θ (fun p => L.bounded p θ) p :=
    (spatialLength_screen L.frame hp (L.screen hp θ).1).le
  have h₂ (v : ℝ) : (L.face v θ).bulk 2 (L.mag θ fun p => L.bounded p θ) ≤
      ENNReal.ofReal ((2*splitCost T prof + K + Cₑ)*η) :=
    (L.face v θ).bulk_two_le ((L.face v θ).tensor_continuousOn
      (L.fields_patch.1.angle_continuousOn L.pos θ)) fun t ht => (L.bounded_leaf θ v ht).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hη))
  refine ⟨L.own_le θ h₀ h₂,L.own_le θ h₀ fun v => Comparison.six_le ENNReal.ofReal_lt_top (h₂ v) ?_⟩
  have hm : ∀ᵐ z ∂CutTrace.areaSlab (L.face v θ).setting, z ∈ ClosedData.cylinder 0 S X :=
    (withDensity_absolutelyContinuous _ _).ae_le (Sharp.slab_closed S ▸
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ))
  refine hm.mono fun z hz => ?_
  exact (Real.enorm_of_nonneg (L.phase.size_nonneg _)).trans_le (ENNReal.ofReal_le_ofReal
    ((L.bounded_size θ (p := (L.face v θ).Φ z) hz.1).trans
      (mul_le_mul_of_nonneg_right (by linarith) hη)))

/-- The own norms of `Y°` from the bounds of the residual on the faces. -/
theorem rest_own {I : Set ℝ} {q N : ℝ≥0∞}
    (hN : ∀ v, (L.face v θ).bulk q (L.mag θ fun p => L.residual L.U p θ) ≤ N) :
    L.own I θ q (fun p => L.rest p θ) ≤ N :=
  L.own_le θ (fun _ hp => (spatialLength_screen L.frame hp (L.screen hp θ).2).trans_le
    (L.rest_le θ)) hN

end Localized

end Curvature.Optical.MassiveShear
