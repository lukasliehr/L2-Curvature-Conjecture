import Curvature.Optical.Bootstrap.Defect
import Curvature.Optical.Bootstrap.Sharp.Threshold
import Curvature.Optical.Massive.Correction.Bilinear.Read
import Curvature.Optical.MassiveShear.Prefix.Fields

/-!
# Component lists and curvature rows of a prefix face

For Theorem `st:fd115-2:massive`, item 3 of `st:a19-massive-shear:setting`. If a tensor field in the
chart has the values of a screen tensor of the phase, then its list in the parallel frame is the
component list of the face. So the curvature fluxes of the sharp prefix bound the bulk norms, with a
factor for the density `n ≥ 1/2`. The four negative norms are partial lists of the full signal.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open _root_.Curvature.Chart (Form)
open Sharp (X slab)
open Sharp.Frame (SlabField ListSpace Word)
open Tensor (oneFormEquiv)

section Size

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ℝ}

/-- One entry of a list. -/
theorem size_le_listSize (g : κ → X → ℝ) (k : κ) :
    CutTrace.size a (g k) ≤ CutTrace.listSize a g := by
  have h : CutTrace.size a (g k) ^ 2 ≤ ∑ j, CutTrace.size a (g j) ^ 2 :=
    Finset.single_le_sum (f := fun j => CutTrace.size a (g j) ^ 2) (fun _ _ => zero_le)
      (Finset.mem_univ k)
  have h₁ := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
  rwa [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num,
    ENNReal.rpow_one] at h₁

/-- A partial list. -/
theorem listSize_le (g : κ → X → ℝ) {e : ι → κ} (he : Function.Injective e) :
    CutTrace.listSize a (fun i => g (e i)) ≤ CutTrace.listSize a g := by
  classical
  refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0:ℝ) ≤ 1/2)
  have h : ∑ i, CutTrace.size a (g (e i)) ^ 2 =
      ∑ k ∈ Finset.univ.map ⟨e,he⟩, CutTrace.size a (g k) ^ 2 := by
    rw [Finset.sum_map]
    rfl
  rw [h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Size

namespace Carries

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} {z : ℝ × X}
    {H : Hodge.Setting S Space Space} (h : Carries H G v θ)

/-- The list of a one-form with the values of a form of the phase. -/
theorem one_list {W : SlabField 0 1} {a : ℝ × Space → (ℝ × Space) →L[ℝ] ℝ}
    (ha : ∀ u, oneFormEquiv X (W z) u = a (H.Φ z) (0,H.Z z u)) :
    H.list W z = h.face.comp (fun p => one (a p)) z := by
  refine PiLp.ext fun i => ?_
  refine (Bootstrap.Defect.one (H.e z.1 z.2) (W z) i).trans ?_
  rw [ha]
  rfl

/-- The list of a bilinear form with the values of a form of the phase. -/
theorem two_list {W : SlabField 0 2} {a : ℝ × Space → Form (ℝ × Space)}
    (ha : ∀ u w, bilinear (W z) u w = a (H.Φ z) (0,H.Z z u) (0,H.Z z w)) :
    H.list W z = h.face.comp (fun p => two (a p)) z := by
  refine PiLp.ext fun i => ?_
  have hi : i = ![i 0,i 1] := by
    funext k
    fin_cases k <;> rfl
  rw [hi]
  refine (Massive.Correction.Bilinear.second_list H W z (i 0) (i 1)).trans ?_
  rw [CutTrace.second,ha]
  rfl

variable (hz : z ∈ ClosedData.cylinder 0 S X)
include hz

/-- The magnitude of a form of the phase is the length of its list. -/
theorem mag_one {W : SlabField 0 1} {a : ℝ × Space → (ℝ × Space) →L[ℝ] ℝ}
    (ha : ∀ u, oneFormEquiv X (W z) u = a (H.Φ z) (0,H.Z z u)) :
    G.mag θ (fun p => one (a p)) (h.face.Φ z) = ‖H.list W z‖ :=
  (h.face.norm_comp hz fun p => one (a p)).symm.trans (congrArg norm (h.one_list ha)).symm

theorem mag_two {W : SlabField 0 2} {a : ℝ × Space → Form (ℝ × Space)}
    (ha : ∀ u w, bilinear (W z) u w = a (H.Φ z) (0,H.Z z u) (0,H.Z z w)) :
    G.mag θ (fun p => two (a p)) (h.face.Φ z) = ‖H.list W z‖ :=
  (h.face.norm_comp hz fun p => two (a p)).symm.trans (congrArg norm (h.two_list ha)).symm

end Carries

section Rows

variable {C : Sharp.Cutoff} {p : Heat.Profiles} {K₀ h η S : ℝ}
    (A : Bootstrap.Selection C p K₀ h η S) {G : Geometry S} {v : ℝ} {θ : Sphere}

/-- The area measure of the face is at most twice the flux measure. -/
theorem flux_measure : CutTrace.areaSlab A.setting ≤ ENNReal.ofReal 2 • A.B.measure A.z := by
  have hs : ∀ᵐ z ∂CutTrace.areaSlab A.setting, z ∈ ClosedData.cylinder 0 S X :=
    (withDensity_absolutelyContinuous _ _).ae_le (by
      rw [show slab S = volume.restrict (ClosedData.cylinder 0 S X) from Sharp.slab_closed S]
      exact ae_restrict_mem (measurableSet_Icc.prod .univ))
  have hn : ∀ᵐ z ∂CutTrace.areaSlab A.setting,
      (2:ℝ)⁻¹ ≤ A.setting.n z ∧ A.setting.n z ≤ 2 := hs.mono fun z hz => by
    have h := A.B.lapse _ (A.setting.mem hz).1
    exact ⟨(by norm_num : (2:ℝ)⁻¹ ≤ 1/2).trans h.1,h.2.trans one_le_two⟩
  exact (Sharp.Frame.both_measures two_pos hn).2

/-- A bulk norm on the face from a term of the flux. -/
theorem flux_term {f g : ℝ × X → ℝ} (hf : ∀ z ∈ ClosedData.cylinder 0 S X, ‖g z‖ ≤ ‖f z‖) :
    eLpNorm g 2 (CutTrace.areaSlab A.setting) ≤ 2 * eLpNorm f 2 (A.B.measure A.z) := by
  have hs : ∀ᵐ z ∂CutTrace.areaSlab A.setting, z ∈ ClosedData.cylinder 0 S X :=
    (withDensity_absolutelyContinuous _ _).ae_le (by
      rw [show slab S = volume.restrict (ClosedData.cylinder 0 S X) from Sharp.slab_closed S]
      exact ae_restrict_mem (measurableSet_Icc.prod .univ))
  refine ((eLpNorm_mono_ae (hs.mono hf)).trans (eLpNorm_mono_measure f (flux_measure A))).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤),smul_eq_mul]
  refine mul_le_mul_left ?_ _
  rw [ENNReal.ofReal_ofNat]
  refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (y := (1 / (2:ℝ≥0∞)).toReal) (z := 1)
    (by norm_num)).trans_eq (ENNReal.rpow_one _)

variable (H : Carries A.setting G v θ)

/-- The bulk curvature norms of item 3. -/
theorem curvature_le : H.face.curvature ≤ 2 * ENNReal.ofReal (K₀*η) := by
  have hb {f : ℝ × X → ℝ} {g : ℝ × Space → ℝ}
      (hf : ∀ z ∈ ClosedData.cylinder 0 S X, ‖g (H.face.Φ z)‖ ≤ ‖f z‖) :
      H.face.bulk 2 g ≤ 2 * eLpNorm f 2 (A.B.measure A.z) := by
    rw [Face.bulk,H.face_areaSlab]
    exact flux_term A hf
  have t₁ : H.face.bulk 2 (G.mag θ fun q => two (G.phase.alpha q θ)) ≤
      2 * eLpNorm (A.setting.length A.setting.α) 2 (A.B.measure A.z) := hb fun z hz => by
    rw [H.mag_two hz (H.alpha_value hz),← A.setting.list_length _ hz]
  have t₂ : H.face.bulk 2 (G.mag θ fun q => one (G.phase.beta q θ)) ≤
      2 * eLpNorm (A.setting.length A.setting.β) 2 (A.B.measure A.z) := hb fun z hz => by
    rw [H.mag_one hz (H.beta_value hz),← A.setting.list_length _ hz]
  have t₃ : H.face.bulk 2 (fun q => G.phase.rho q θ) ≤
      2 * eLpNorm A.setting.ρ 2 (A.B.measure A.z) := hb fun z hz => by
    rw [H.rho_value hz]
    rfl
  have t₄ : H.face.bulk 2 (fun q => G.phase.sigma G.o q θ) ≤
      2 * eLpNorm (A.B.sigma A.z) 2 (A.B.measure A.z) := hb fun z hz =>
    (congrArg norm (H.sigma_value hz)).symm.le
  have t₅ : H.face.bulk 2 (G.mag θ fun q => one (betaBar G.phase q θ)) ≤
      2 * eLpNorm (A.setting.length (A.B.betaBar A.z)) 2 (A.B.measure A.z) := hb fun z hz => by
    have h₁ (u : X) : oneFormEquiv X (A.B.betaBar A.z z) u =
        betaBar G.phase (A.setting.Φ z) θ (0,A.setting.Z z u) :=
      (A.B.betaBar_apply A.z z u).trans (H.betaBar_value hz u)
    rw [H.mag_one hz (a := fun q => betaBar G.phase q θ) h₁,← A.setting.list_length _ hz]
  refine (add_le_add (add_le_add (add_le_add (add_le_add t₁ t₂) t₃) t₄) t₅).trans ?_
  simp only [← mul_add]
  exact mul_le_mul_right A.bounds.flux _

/-- The four negative norms of item 3. -/
theorem curvatureTrace_le :
    H.face.curvatureTrace ≤ 4 * ENNReal.ofReal (Bootstrap.massiveCost K₀ * η) := by
  let c := ENNReal.ofReal (Bootstrap.massiveCost K₀ * η)
  have hs : ∀ t ∈ Icc 0 S, CutTrace.signalSize A.setting t ≤ c := fun t ht =>
    (le_iSup₂_of_le t ht le_rfl).trans (le_self_add.trans A.trace_bound)
  have hz {t : ℝ} (ht : t ∈ Icc 0 S) (y : X) : (t,y) ∈ ClosedData.cylinder 0 S X :=
    ⟨ht,mem_univ _⟩
  have t₁ : H.face.negative (fun q => G.phase.rho q θ) ≤ c := iSup₂_le fun t ht => by
    have h₁ : (fun y => G.phase.rho (H.face.Φ (t,y)) θ) =
        fun y => CutTrace.signal A.setting (t,y) 0 := funext fun y => (H.rho_value (hz ht y)).symm
    rw [h₁]
    exact (size_le_listSize (fun i y => CutTrace.signal A.setting (t,y) i) 0).trans (hs t ht)
  have t₂ : H.face.negative (fun q => G.phase.sigma G.o q θ) ≤ c := iSup₂_le fun t ht => by
    have h₁ : (fun y => G.phase.sigma G.o (H.face.Φ (t,y)) θ) =
        fun y => CutTrace.signal A.setting (t,y) 1 := funext fun y => (H.sigma_value (hz ht y)).symm
    rw [h₁]
    exact (size_le_listSize (fun i y => CutTrace.signal A.setting (t,y) i) 1).trans (hs t ht)
  have t₃ : H.face.negativeOne (fun q => G.phase.beta q θ) ≤ c := iSup₂_le fun t ht => by
    have h₁ : (fun (i : Fin 2) y => G.phase.beta (H.face.Φ (t,y)) θ (H.face.E (t,y) i)) =
        fun i y => CutTrace.signal A.setting (t,y) (![2,3] i) := funext fun i => funext fun y => by
      refine (H.beta_value (hz ht y) (A.setting.e t y i)).symm.trans ?_
      fin_cases i <;> rfl
    rw [h₁]
    exact (listSize_le (fun i y => CutTrace.signal A.setting (t,y) i) (by decide)).trans (hs t ht)
  have t₄ : H.face.negativeOne (fun q => betaBar G.phase q θ) ≤ c := iSup₂_le fun t ht => by
    have h₁ : (fun (i : Fin 2) y => betaBar G.phase (H.face.Φ (t,y)) θ (H.face.E (t,y) i)) =
        fun i y => CutTrace.signal A.setting (t,y) (![4,5] i) := funext fun i => funext fun y => by
      refine (H.betaBar_value (hz ht y) (A.setting.e t y i)).symm.trans ?_
      fin_cases i <;> rfl
    rw [h₁]
    exact (listSize_le (fun i y => CutTrace.signal A.setting (t,y) i) (by decide)).trans (hs t ht)
  refine (add_le_add (add_le_add (add_le_add t₁ t₂) t₃) t₄).trans_eq ?_
  ring

end Rows
end Curvature.Optical.MassiveShear.Prefix
