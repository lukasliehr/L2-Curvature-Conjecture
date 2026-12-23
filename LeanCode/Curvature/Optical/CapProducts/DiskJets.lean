import Curvature.Initial.Coercivity.Setting
import Curvature.Optical.CapProducts.Scalar

/-!
# Products of functions on the angular disk

For the disk estimate in Lemma `st:fd136-4:tensor`. A function has the order m and the size B if it
is bounded by B, its first partials by `mB` and its mixed partial by `m²B`. Orders add and sizes
multiply under products, which counts the terms of the product rule. A smooth function on the sphere
gives such a function in the chordal disk of radius h.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology Real RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open Dispersive (angularD)
open Initial.CapArea (Frame Plane disk chart)
open Initial.Coercivity (velocity smallDisk)
open PhaseSlab (roundH)
open Sobolev (axis)

namespace DiskControlled

variable {A B : ℝ} {f g : Plane → ℂ}

theorem nonneg (hf : DiskControlled A f) : 0 ≤ A :=
  (norm_nonneg _).trans (hf.2 0 (Metric.mem_closedBall_self zero_le_one))

theorem mono (hf : DiskControlled A f) (h : A ≤ B) : DiskControlled B f :=
  ⟨hf.1,fun z hz => (hf.2 z hz).trans h⟩

theorem add (hf : DiskControlled A f) (hg : DiskControlled B g) :
    DiskControlled (A+B) fun z => f z + g z :=
  ⟨hf.1.add hg.1,fun z hz => (norm_add_le _ _).trans (add_le_add (hf.2 z hz) (hg.2 z hz))⟩

theorem mul (hf : DiskControlled A f) (hg : DiskControlled B g) :
    DiskControlled (A*B) fun z => f z * g z :=
  ⟨hf.1.mul hg.1,fun z hz => (norm_mul _ _).trans_le
    (mul_le_mul (hf.2 z hz) (hg.2 z hz) (norm_nonneg _) hf.nonneg)⟩

theorem const {c : ℂ} (h : ‖c‖ ≤ A) : DiskControlled A fun _ => c :=
  ⟨continuousOn_const,fun _ _ => h⟩

end DiskControlled

/-- A function on the disk with the size B and the order m. -/
structure DiskJet (m B : ℝ) (f : Plane → ℂ) where
  z₁ : Plane → ℂ
  z₂ : Plane → ℂ
  z₁z₂ : Plane → ℂ
  dz₁ : ∀ z ∈ Metric.ball (0:Plane) 1, HasDerivAt (fun s : ℝ => f (z + s • axis 0)) (z₁ z) 0
  dz₂ : ∀ z ∈ Metric.ball (0:Plane) 1, HasDerivAt (fun s : ℝ => f (z + s • axis 1)) (z₂ z) 0
  dz₁z₂ : ∀ z ∈ Metric.ball (0:Plane) 1, HasDerivAt (fun s : ℝ => z₂ (z + s • axis 0)) (z₁z₂ z) 0
  value : DiskControlled B f
  bz₁ : DiskControlled (m*B) z₁
  bz₂ : DiskControlled (m*B) z₂
  bz₁z₂ : DiskControlled (m^2*B) z₁z₂

namespace DiskJet

variable {m m' B B' : ℝ} {f f' : Plane → ℂ}

private theorem line_mul {f g : Plane → ℂ} {f' g' : ℂ} {z e : Plane}
    (hf : HasDerivAt (fun s : ℝ => f (z + s • e)) f' 0)
    (hg : HasDerivAt (fun s : ℝ => g (z + s • e)) g' 0) :
    HasDerivAt (fun s : ℝ => f (z + s • e) * g (z + s • e)) (f' * g z + f z * g') 0 := by
  have h := hf.fun_mul hg
  rwa [zero_smul,add_zero] at h

/-- The jet of an equal function. -/
def congr (d : DiskJet m B f) (h : f = f') : DiskJet m B f' := h ▸ d

/-- The order can be increased. -/
def raise (d : DiskJet m B f) (h0 : 0 ≤ m) (h : m ≤ m') : DiskJet m' B f :=
  have hB := d.value.nonneg
  { z₁ := d.z₁
    z₂ := d.z₂
    z₁z₂ := d.z₁z₂
    dz₁ := d.dz₁
    dz₂ := d.dz₂
    dz₁z₂ := d.dz₁z₂
    value := d.value
    bz₁ := d.bz₁.mono (mul_le_mul_of_nonneg_right h hB)
    bz₂ := d.bz₂.mono (mul_le_mul_of_nonneg_right h hB)
    bz₁z₂ := d.bz₁z₂.mono (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) hB) }

/-- Orders add and sizes multiply. -/
def mul (d : DiskJet m B f) (d' : DiskJet m' B' f') :
    DiskJet (m+m') (B*B') fun z => f z * f' z where
  z₁ := fun z => d.z₁ z * f' z + f z * d'.z₁ z
  z₂ := fun z => d.z₂ z * f' z + f z * d'.z₂ z
  z₁z₂ := fun z => (d.z₁z₂ z * f' z + d.z₂ z * d'.z₁ z) + (d.z₁ z * d'.z₂ z + f z * d'.z₁z₂ z)
  dz₁ := fun z hz => line_mul (d.dz₁ z hz) (d'.dz₁ z hz)
  dz₂ := fun z hz => line_mul (d.dz₂ z hz) (d'.dz₂ z hz)
  dz₁z₂ := fun z hz => (line_mul (d.dz₁z₂ z hz) (d'.dz₁ z hz)).fun_add
    (line_mul (d.dz₁ z hz) (d'.dz₁z₂ z hz))
  value := d.value.mul d'.value
  bz₁ := ((d.bz₁.mul d'.value).add (d.value.mul d'.bz₁)).mono (le_of_eq (by ring))
  bz₂ := ((d.bz₂.mul d'.value).add (d.value.mul d'.bz₂)).mono (le_of_eq (by ring))
  bz₁z₂ := (((d.bz₁z₂.mul d'.value).add (d.bz₂.mul d'.bz₁)).add
    ((d.bz₁.mul d'.bz₂).add (d.value.mul d'.bz₁z₂))).mono (le_of_eq (by ring))

/-- A constant has every order. -/
def const {c : ℂ} (hc : ‖c‖ ≤ B) (hm : 0 ≤ m) : DiskJet m B fun _ => c where
  z₁ := fun _ => 0
  z₂ := fun _ => 0
  z₁z₂ := fun _ => 0
  dz₁ := fun _ _ => hasDerivAt_const _ _
  dz₂ := fun _ _ => hasDerivAt_const _ _
  dz₁z₂ := fun _ _ => hasDerivAt_const _ _
  value := .const hc
  bz₁ := .const (norm_zero.trans_le (mul_nonneg hm ((norm_nonneg _).trans hc)))
  bz₂ := .const (norm_zero.trans_le (mul_nonneg hm ((norm_nonneg _).trans hc)))
  bz₁z₂ := .const (norm_zero.trans_le (mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans hc)))

/-- The product of k functions of the order m has the order `km`. -/
theorem prod : ∀ (k : ℕ) (f : Fin k → Plane → ℂ),
    (∀ i, Nonempty (DiskJet m B (f i))) →
      Nonempty (DiskJet (k*m) (B^k) fun z => ∏ i, f i z) := by
  intro k
  induction k with
  | zero =>
    intro f _
    refine ⟨(const (m := ((0:ℕ):ℝ)*m) (B := B^0) (c := 1) (by simp) (by simp)).congr ?_⟩
    exact funext fun z => by simp
  | succ k ih =>
    intro f hf
    obtain ⟨d⟩ := hf 0
    obtain ⟨d'⟩ := ih (fun i => f i.succ) fun i => hf i.succ
    have h1 : m + k*m = ((k+1:ℕ):ℝ)*m := by
      push_cast
      ring
    have h2 : B * B^k = B^(k+1) := (pow_succ' B k).symm
    have h3 : (fun z => f 0 z * ∏ i : Fin k, f i.succ z) = fun z => ∏ i, f i z :=
      funext fun z => (Fin.prod_univ_succ fun i => f i z).symm
    rw [← h1,← h2,← h3]
    exact ⟨d.mul d'⟩

/-- The partials of a function of order at least one are bounded by `m²B`. -/
def toBounds (d : DiskJet m B f) (hm : 1 ≤ m) : DiskBounds (m^2*B) f :=
  have hB := d.value.nonneg
  have h1 : m*B ≤ m^2*B := mul_le_mul_of_nonneg_right (by nlinarith) hB
  have h0 : B ≤ m^2*B := le_mul_of_one_le_left hB (one_le_pow₀ hm)
  { z₁ := d.z₁
    z₂ := d.z₂
    z₁z₂ := d.z₁z₂
    dz₁ := d.dz₁
    dz₂ := d.dz₂
    dz₁z₂ := d.dz₁z₂
    value := d.value.mono h0
    bz₁ := d.bz₁.mono h1
    bz₂ := d.bz₂.mono h1
    bz₁z₂ := d.bz₁z₂ }

end DiskJet

/-! ### Functions on the sphere -/

section Sphere

variable {ν : Sphere} (b : Frame ν) {h : ℝ}

theorem scaled_mem (h0 : 0 < h) (h1 : h ≤ 1) {z : Plane} (hz : z ∈ Metric.closedBall (0:Plane) 1) :
    ‖h • z‖ ≤ h ∧ h • z ∈ smallDisk := by
  have h2 : ‖h • z‖ ≤ h := by
    rw [norm_smul,Real.norm_of_nonneg h0.le]
    exact mul_le_of_le_one_right h0.le (mem_closedBall_zero_iff.mp hz)
  refine ⟨h2,mem_closedBall_zero_iff.mpr (h2.trans ?_)⟩
  linarith [Real.pi_gt_three]

private theorem line_scaled {Q : Plane → ℝ} (hQ : ContDiffOn ℝ ∞ Q disk) (h0 : 0 < h) (h1 : h ≤ 1)
    (a : Plane) {z : Plane} (hz : z ∈ Metric.ball (0:Plane) 1) :
    HasDerivAt (fun s : ℝ => ((Q (h • (z + s • a)) : ℝ) : ℂ)) ((h * velocity Q a (h • z) : ℝ) : ℂ)
      0 := by
  have hy : h • z ∈ disk :=
    Initial.Coercivity.disk_subset (scaled_mem h0 h1 (Metric.ball_subset_closedBall hz)).2
  have hd : HasFDerivAt Q (fderiv ℝ Q (h • z)) (h • z) :=
    ((hQ.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => h • (z + s • a)) (h • ((1:ℝ) • a)) 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add z).const_smul h
  have h2 := (hd.comp_hasDerivAt_of_eq (0:ℝ) hl (by rw [zero_smul,add_zero])).ofReal_comp
  refine h2.congr_deriv ?_
  rw [one_smul,map_smul,smul_eq_mul]
  rfl

private theorem scaled_controlled {Q : Plane → ℝ} (hQ : ContDiffOn ℝ ∞ Q disk) (h0 : 0 < h)
    (h1 : h ≤ 1) {A : ℝ} (hA : ∀ z ∈ Metric.closedBall (0:Plane) 1, |Q (h • z)| ≤ A) :
    DiskControlled A fun z => ((Q (h • z) : ℝ) : ℂ) := by
  refine ⟨Complex.continuous_ofReal.comp_continuousOn (hQ.continuousOn.comp
    (continuous_id.const_smul h).continuousOn fun z hz =>
      Initial.Coercivity.disk_subset (scaled_mem h0 h1 hz).2),fun z hz => ?_⟩
  rw [Complex.norm_real]
  exact hA z hz

/-- A smooth function on the sphere with the size B on the cap of radius `h ≤ 1` and with angular
derivatives bounded by s has the order m in the disk if `C h s ≤ mB`. -/
theorem sphere_jet : ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν : Sphere} (b : Frame ν) {F : Sphere → ℝ},
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ F → ∀ {h s m B : ℝ}, 0 < h → h ≤ 1 → 1 ≤ m →
    (∀ θ : Sphere, ‖(θ:Space) - ν‖ ≤ h → |F θ| ≤ B) → (∀ θ, ‖angularD F θ‖ ≤ s) →
    (∀ θ, ‖roundH F θ‖ ≤ s) → C*(h*s) ≤ m*B →
      Nonempty (DiskJet m B fun z => ((F (chart b (h • z)) : ℝ) : ℂ)) := by
  obtain ⟨C,hC,hb⟩ := Initial.Coercivity.coordinate_bounds
  refine ⟨4*C,by linarith,fun {ν} b {F} hF {h s m B} h0 h1 hm hB hs hs' hK => ?_⟩
  let P : Plane → ℝ := F ∘ chart b
  have hP : ContDiffOn ℝ ∞ P disk :=
    contMDiffOn_iff_contDiffOn.mp (hF.comp_contMDiffOn (Initial.CapArea.chart_smooth b))
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs ν)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ν (by rw [sub_self,norm_zero]; exact h0.le))
  have hv (a : Plane) := Initial.Coercivity.velocity_smooth hP a
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 2 F :=
    hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have k1 (θ : Sphere) : Initial.Coercivity.size F 1 θ ≤ 2*s :=
    (size_first_le hF.contMDiffAt).trans (by linarith [hs θ])
  have k2 (θ : Sphere) : Initial.Coercivity.size F 2 θ ≤ 2*s :=
    (size_second_le hF.contMDiffAt).trans (by linarith [hs' θ])
  have b1 (i : Fin 2) (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 1) :
      |h * velocity P (axis i) (h • z)| ≤ m*B := by
    rw [abs_mul,abs_of_pos h0]
    calc h * |velocity P (axis i) (h • z)| ≤ h * (C * (2*s)) := by
          refine mul_le_mul_of_nonneg_left ?_ h0.le
          exact ((hb b F h2 _ (scaled_mem h0 h1 hz).2).1 i).trans
            (mul_le_mul_of_nonneg_left (k1 _) (by linarith))
      _ ≤ 4*C*(h*s) := by
          have k3 : 0 ≤ C*(h*s) := by positivity
          linarith
      _ ≤ _ := hK
  have b2 (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 1) :
      |h * (h * velocity (velocity P (axis 1)) (axis 0) (h • z))| ≤ m^2*B := by
    rw [abs_mul,abs_mul,abs_of_pos h0]
    have k3 := (hb b F h2 _ (scaled_mem h0 h1 hz).2).2 0 1
    have k5 := k1 (chart b (h • z))
    have k6 := k2 (chart b (h • z))
    have k4 : |velocity (velocity P (axis 1)) (axis 0) (h • z)| ≤ C * (4*s) :=
      k3.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    calc h * (h * |velocity (velocity P (axis 1)) (axis 0) (h • z)|) ≤ 1 * (h * (C * (4*s))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left k4 h0.le) (by positivity) zero_le_one
      _ = 4*C*(h*s) := by ring
      _ ≤ m*B := hK
      _ ≤ m^2*B := mul_le_mul_of_nonneg_right (by nlinarith) hB0
  exact ⟨{
    z₁ := fun z => ((h * velocity P (axis 0) (h • z) : ℝ) : ℂ)
    z₂ := fun z => ((h * velocity P (axis 1) (h • z) : ℝ) : ℂ)
    z₁z₂ := fun z => ((h * (h * velocity (velocity P (axis 1)) (axis 0) (h • z)) : ℝ) : ℂ)
    dz₁ := fun z hz => line_scaled hP h0 h1 (axis 0) hz
    dz₂ := fun z hz => line_scaled hP h0 h1 (axis 1) hz
    dz₁z₂ := fun z hz => by
      have h3 := (line_scaled (hv (axis 1)) h0 h1 (axis 0) hz).const_mul (h:ℂ)
      refine (h3.congr_deriv (Complex.ofReal_mul _ _).symm).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
      exact Complex.ofReal_mul _ _
    value := scaled_controlled hP h0 h1 fun z hz => by
      refine hB _ ?_
      rw [Initial.CapArea.chart_radius b (Initial.Coercivity.disk_subset (scaled_mem h0 h1 hz).2)]
      exact (scaled_mem h0 h1 hz).1
    bz₁ := scaled_controlled (Q := fun y => h * velocity P (axis 0) y)
      (contDiffOn_const.mul (hv (axis 0))) h0 h1 (b1 0)
    bz₂ := scaled_controlled (Q := fun y => h * velocity P (axis 1) y)
      (contDiffOn_const.mul (hv (axis 1))) h0 h1 (b1 1)
    bz₁z₂ := scaled_controlled (Q := fun y => h * (h * velocity (velocity P (axis 1)) (axis 0) y))
      (contDiffOn_const.mul (contDiffOn_const.mul
        (Initial.Coercivity.velocity_smooth (hv (axis 1)) (axis 0)))) h0 h1 b2 }⟩

end Sphere

end Curvature.Optical.CapProducts
