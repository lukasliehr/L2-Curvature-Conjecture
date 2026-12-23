import Curvature.ProductSlab.Completed.ComplexBridge
import Curvature.ProductSlab.Completed.SmoothPaths
import Curvature.ProductSlab.Impulse.ChartSlab
import Curvature.ProductSlab.Restrict

/-!
# Frame derivatives of functions on the strip

For `st:fd160-1:path-limit`. The derivative `e_pf = e_p^a∂_af` of a function on the strip is a
combination of its coordinate derivatives with the smooth components of the frame of the leaves.
For a complex function which is smooth on the closed strip, the Hermitian lengths of `d²f`, of the
commutator `[□,e_p]f` and of `aT²f` on the window are the lengths of these functions of the strip.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (axis)
open Wave (dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} (D : Framed S) {W : Window S} {lam K : ℝ}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Framed

/-- The legs of the frame over a window are the ones of the full product. -/
theorem legAt_incl (W : Window S) (i : Fin 3) (r : W.J) (x : Space) :
    D.legAt i (r,x) = D.leg W i (r,x) := by
  have hc (j : Fin 3) : SmoothScalar A fun q : D.J × Space => q.2 j :=
    slice_constant (J := D.J) (f := fun x : Space => x j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hl (V : Window S) (j : Fin 3) (q : V.J × Space) :
      (D.setting V).d (fun q : V.J × Space => q.2 j) q i = D.leg V i q j := by
    obtain ⟨s,y⟩ := q
    rw [D.d_slice V (slice_constant (f := fun x : Space => x j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)]
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (D.leg V i (s,y)))
      (EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ).fderiv
  refine PiLp.ext fun j => ?_
  rw [legAt,D.nearest_of W r]
  have h := congrFun (D.d_cut (V := W) (W := D.full) W.sub (hc j).mdifferentiable (r,x)) i
  exact ((hl W j (r,x)).symm.trans
    (h.trans (hl D.full j (Optical.ReferenceCut.cut W.sub (r,x))))).symm

/-- The derivative `e_pf = e_p^a∂_af` of a function on the strip along the frame of the leaves. -/
def frameD (p : Fin 3) (f : ℝ × Space → E) (z : ℝ × Space) : E := ∑ a, D.legAt p z a • dx f a z

theorem frameD_slice {f : ℝ × Space → E} {t : ℝ} {x : Space}
    (h : DifferentiableAt ℝ (fun y => f (t,y)) x) (p : Fin 3) :
    D.frameD p f (t,x) = fderiv ℝ (fun y => f (t,y)) x (D.legAt p (t,x)) := by
  rw [Restart.Completed.apply_eq_sum (fderiv ℝ (fun y => f (t,y)) x)]
  exact Finset.sum_congr rfl fun a _ => congrArg (D.legAt p (t,x) a • ·) (dx_slice h a)

theorem leg_component (W : Window S) (p a : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => D.legAt p z a) (strip W.a W.b) :=
  (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((D.legAt_smooth p).mono (prod_mono W.sub Subset.rfl))

section Smooth

variable {D} {f : ℝ × Space → E} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b))
include hf

theorem strip_dx (i : Fin 3) : ContDiffOn ℝ ∞ (dx f i) (strip W.a W.b) :=
  (smooth_dx W.lt isOpen_univ (hf.mono inter_subset_left) i).mono fun p hp => ⟨hp,mem_univ p⟩

theorem frameD_smooth (p : Fin 3) : ContDiffOn ℝ ∞ (D.frameD p f) (strip W.a W.b) :=
  ContDiffOn.sum fun a _ => (D.leg_component W p a).smul (strip_dx hf a)

theorem frameD_clm (p : Fin 3) (L : E →L[ℝ] F) {z : ℝ × Space} (hz : z ∈ strip W.a W.b) :
    D.frameD p (fun q => L (f q)) z = L (D.frameD p f z) := by
  have hd : DifferentiableOn ℝ f (part W.a W.b univ) :=
    (hf.mono inter_subset_left).differentiableOn (by simp)
  rw [frameD,frameD,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dx_clm isOpen_univ ⟨hz,mem_univ z⟩ hd L a,map_smul]

omit hf in
theorem frameD_congr {g : ℝ × Space → E} (h : EqOn f g (strip W.a W.b)) (p : Fin 3) :
    EqOn (D.frameD p f) (D.frameD p g) (strip W.a W.b) := by
  intro z hz
  refine Finset.sum_congr rfl fun a _ => congrArg (D.legAt p z a • ·) ?_
  exact congrArg (fun F : ℝ → E => deriv F 0) (funext fun s => h ⟨hz.1,mem_univ _⟩)

theorem frameD_sub {g : ℝ × Space → E} (hg : ContDiffOn ℝ ∞ g (strip W.a W.b)) (p : Fin 3) :
    EqOn (D.frameD p fun z => f z - g z) (fun z => D.frameD p f z - D.frameD p g z)
      (strip W.a W.b) := by
  intro z hz
  have hd {f : ℝ × Space → E} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) :
      DifferentiableOn ℝ f (part W.a W.b univ) :=
    (hf.mono inter_subset_left).differentiableOn (by simp)
  change ∑ a, _ = ∑ a, _ - ∑ a, _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dx_sub' isOpen_univ (hd hf) (hd hg) ⟨hz,mem_univ z⟩ a,smul_sub]

end Smooth

section Lengths

/-- The frame derivatives of a real function on the window. -/
theorem d_incl {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) (q : W.J × Space)
    (p : Fin 3) : (D.setting W).d (f ∘ incl) q p = D.frameD p f (incl q) := by
  obtain ⟨r,x⟩ := q
  have hs : DifferentiableAt ℝ (fun y => f ((r:ℝ),y)) x :=
    (Restart.Completed.slice_smooth (f := fun t x => f (t,x)) hf r.2).differentiable (by simp) x
  rw [D.d_slice W (strip_scalar hf),← D.legAt_incl W]
  exact (D.frameD_slice hs p).symm

variable {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b))
include hf

theorem d_parts (p : Fin 3) :
    (fun q => (D.setting W).d (fun q : W.J × Space => (f (incl q)).re) q p) =
      (fun z => (D.frameD p f z).re) ∘ incl ∧
    (fun q => (D.setting W).d (fun q : W.J × Space => (f (incl q)).im) q p) =
      (fun z => (D.frameD p f z).im) ∘ incl :=
  ⟨funext fun q => (D.d_incl (strip_parts hf).1 q p).trans
      (frameD_clm hf p Complex.reCLM ⟨q.1.2,mem_univ _⟩),
    funext fun q => (D.d_incl (strip_parts hf).2 q p).trans
      (frameD_clm hf p Complex.imCLM ⟨q.1.2,mem_univ _⟩)⟩

/-- The Hermitian length of `d²f` is the square-sum length of the array `(e_pe_qf)`. -/
theorem herm_second (q : W.J × Space) :
    herm (secondLen (D.setting W)) (f ∘ incl : W.J × Space → ℂ) q =
      √(∑ j, ∑ i, ‖D.frameD i (D.frameD j f) (incl q)‖ ^ 2) := by
  have h (j : Fin 3) := D.d_parts hf j
  have k (j : Fin 3) := D.d_parts (frameD_smooth (D := D) hf j)
  have h₁ : secondLen (D.setting W) (fun q : W.J × Space => (f (incl q)).re) q ^ 2 =
      ∑ j, ∑ i, (D.frameD i (D.frameD j f) (incl q)).re ^ 2 := by
    rw [secondLen,Real.sq_sqrt (Finset.sum_nonneg fun j _ => arraySq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [(h j).1]
    exact congrArg (· ^ 2) (congrFun (k j i).1 q)
  have h₂ : secondLen (D.setting W) (fun q : W.J × Space => (f (incl q)).im) q ^ 2 =
      ∑ j, ∑ i, (D.frameD i (D.frameD j f) (incl q)).im ^ 2 := by
    rw [secondLen,Real.sq_sqrt (Finset.sum_nonneg fun j _ => arraySq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [(h j).2]
    exact congrArg (· ^ 2) (congrFun (k j i).2 q)
  refine congrArg Real.sqrt ((congrArg₂ (· + ·) h₁ h₂).trans ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

variable {D} (hc : D.Cut W lam K)
include hc

theorem Cut.wave_smooth : ContDiffOn ℝ ∞ (hc.normal.wave f) (strip W.a W.b) :=
  (hc.normal.smooth_wave isOpen_univ (hf.mono inter_subset_left)).mono fun p hp => ⟨hp,mem_univ p⟩

theorem Cut.box_parts :
    (D.setting W).box (fun q : W.J × Space => (f (incl q)).re) =
      (fun p => (hc.normal.wave f p).re) ∘ incl ∧
    (D.setting W).box (fun q : W.J × Space => (f (incl q)).im) =
      (fun p => (hc.normal.wave f p).im) ∘ incl :=
  ⟨funext fun q => congrArg Complex.re (hc.complexBox_incl hf q),
    funext fun q => congrArg Complex.im (hc.complexBox_incl hf q)⟩

/-- The Hermitian length of the commutator `[□,e_p]f`. -/
theorem Cut.herm_comm (p : Fin 3) (q : W.J × Space) :
    herm (commLen (D.setting W) p) (f ∘ incl : W.J × Space → ℂ) q =
      ‖hc.normal.wave (D.frameD p f) (incl q) - D.frameD p (hc.normal.wave f) (incl q)‖ := by
  have h := D.d_parts hf p
  have hw := D.d_parts (hc.wave_smooth hf) p
  have hd := hc.box_parts (frameD_smooth (D := D) hf p)
  have hb := hc.box_parts hf
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine congrArg₂ (fun u v : ℝ => √(u + v)) ?_ ?_
  · refine (sq_abs _).trans (congrArg (· ^ 2) ?_)
    change (D.setting W).box (fun q => (D.setting W).d _ q p) q - (D.setting W).d
      ((D.setting W).box _) q p = _
    rw [Complex.sub_re]
    exact congrArg₂ (· - ·) ((congrArg (fun u => (D.setting W).box u q) h.1).trans
      (congrFun hd.1 q)) ((congrArg (fun u => (D.setting W).d u q p) hb.1).trans (congrFun hw.1 q))
  · refine (sq_abs _).trans (congrArg (· ^ 2) ?_)
    change (D.setting W).box (fun q => (D.setting W).d _ q p) q - (D.setting W).d
      ((D.setting W).box _) q p = _
    rw [Complex.sub_im]
    exact congrArg₂ (· - ·) ((congrArg (fun u => (D.setting W).box u q) h.2).trans
      (congrFun hd.2 q)) ((congrArg (fun u => (D.setting W).d u q p) hb.2).trans (congrFun hw.2 q))

/-- The Hermitian length of `aT²f`. -/
theorem Cut.herm_acc (q : W.J × Space) :
    herm (lapseSecond (D.setting W)) (f ∘ incl : W.J × Space → ℂ) q =
      lapseLen (D.setting W) q * ‖hc.normal.vel (hc.normal.vel f) (incl q)‖ := by
  have h := hc.T_parts hf
  have k := hc.T_parts (hc.vel_smooth hf)
  have h₁ : (D.setting W).T ((D.setting W).T fun q : W.J × Space => (f (incl q)).re) q =
      (hc.normal.vel (hc.normal.vel f) (incl q)).re :=
    (congrArg (fun u => (D.setting W).T u q) h.1).trans (congrFun k.1 q)
  have h₂ : (D.setting W).T ((D.setting W).T fun q : W.J × Space => (f (incl q)).im) q =
      (hc.normal.vel (hc.normal.vel f) (incl q)).im :=
    (congrArg (fun u => (D.setting W).T u q) h.2).trans (congrFun k.2 q)
  have hl : 0 ≤ lapseLen (D.setting W) q := Real.sqrt_nonneg _
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine Eq.trans (congrArg₂ (fun u v : ℝ => √((lapseLen (D.setting W) q * |u|) ^ 2 +
    (lapseLen (D.setting W) q * |v|) ^ 2)) h₁ h₂) ?_
  rw [mul_pow,mul_pow,sq_abs,sq_abs,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hl]

end Lengths

/-- The components `a_p = e_p(log n)` of the acceleration on the strip. -/
def accAt (p : Fin 3) (z : ℝ × Space) : ℝ := (D.lapseAt z)⁻¹ * D.frameD p D.lapseAt z

theorem accAt_incl (W : Window S) (p : Fin 3) (q : W.J × Space) :
    D.accAt p (incl q) = (D.setting W).a p q := by
  have h₀ : D.n W q ≠ 0 := (lapse_pos ((D.setting W).timelike q)).ne'
  have h₁ : D.lapseAt ∘ incl = (D.n W : W.J × Space → ℝ) := funext fun q => D.lapseAt_eq W q
  rw [accAt,← D.d_incl (W := W) (D.lapseAt_smooth W) q p,h₁,D.lapseAt_eq W]
  refine (congrArg ((D.n W q)⁻¹ * ·) ((D.setting W).d_lapse p q)).trans ?_
  exact inv_mul_cancel_left₀ h₀ _

theorem accAt_smooth (hc : D.Cut W lam K) (p : Fin 3) :
    ContDiffOn ℝ ∞ (D.accAt p) (strip W.a W.b) :=
  ((D.lapseAt_smooth W).inv fun _ hz => (hc.normal.n_pos hz).ne').mul
    (frameD_smooth (D := D) (D.lapseAt_smooth W) p)

theorem lapseLen_incl (W : Window S) (q : W.J × Space) :
    lapseLen (D.setting W) q = √(∑ p, D.accAt p (incl q) ^ 2) :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun p _ =>
    congrArg (· ^ 2) (D.accAt_incl W p q).symm)

end Framed

/-- Frame derivatives preserve the smooth functions on the strip with bounded support. -/
theorem StripField.frameD {f : ℝ × Space → ℂ} (h : StripField W.a W.b f) (D : Framed S)
    (p : Fin 3) : StripField W.a W.b (D.frameD p f) :=
  StripField.sum h Finset.univ fun a _ => (h.dx a).smul (D.leg_component W p a)

end Curvature.ProductSlab
